/*
 * Adresses parisiennes : lecture du champ "Domicile" et consultation des
 * géocodages validés (Data/adresses_geocodees.json).
 *
 * Partagé par la carte « Où habitaient-ils à Paris ? » (pitie-app.js) et la
 * page de validation (validation-adresses.html) : les deux doivent calculer
 * exactement la même clé de rue, sinon une rue validée ne serait jamais
 * retrouvée par la carte. Ne changez streetKey() qu'en connaissance de cause
 * (les clés déjà enregistrées dans adresses_geocodees.json en dépendent).
 *
 * Exporte window.PitieAdresses.
 */
(function () {
    'use strict';

    // Domiciles qui ne sont pas une adresse (transferts, sans domicile…)
    const NON_ADDRESS_RE = /^(n\/?c\.?$|sans\s+(domicile|asile)|venant\b|arrivant\b|par\s+[ée]vacuation|en\s+cet\s+h[oô]pital|h[oô]pital|hotel[\s-]dieu)/i;

    // Mots qui, seuls, ne désignent pas une rue précise.
    const TYPE_WORDS = new Set(['rue', 'place', 'quai', 'cour', 'passage', 'impasse', 'cul', 'de', 'sac', 'boulevard',
        'faubourg', 'marche', 'pont', 'port', 'allee', 'avenue', 'cloitre', 'carrefour', 'barriere', 'chemin',
        'ruelle', 'enclos', 'cite', 'du', 'des', 'la', 'le', 'les', 'd', 'l']);

    function stripAccents(s) {
        return s.normalize('NFD').replace(/[̀-ͯ]/g, '');
    }

    // "Rue Saint-Victor", "rue St Victor", "Rue Saint Victor" -> "rue saint victor"
    function streetKey(name) {
        return stripAccents(String(name || ''))
            .toLowerCase()
            .replace(/œ/g, 'oe').replace(/æ/g, 'ae')
            .replace(/[^a-z0-9]+/g, ' ')
            .trim()
            .split(' ')
            .map((t) => ({ st: 'saint', ste: 'sainte', sts: 'saints', bd: 'boulevard', boul: 'boulevard', fg: 'faubourg', faub: 'faubourg', fbg: 'faubourg' }[t] || t))
            .join(' ');
    }

    // Partie significative d'une clé (sans "rue", "de la", ...) — vide si la
    // clé ne nomme aucune rue ("rue", "rue ..."). Sert au classement des
    // ressemblances, PAS à décider que deux voies sont la même : elle
    // confond « rue Saint-Martin » et « boulevard Saint-Martin ».
    function coreKey(key) {
        return key.split(' ').filter((t) => !TYPE_WORDS.has(t)).join(' ');
    }

    // Identité d'une voie : la clé sans le seul mot « rue » ni les articles.
    // « rue du Faubourg Saint-Martin » = « Faubourg Saint-Martin »
    // ≠ « rue Saint-Martin » ≠ « boulevard Saint-Martin » ≠ « impasse du Paon ».
    const NAME_DROP = new Set(['rue', 'de', 'du', 'des', 'la', 'le', 'les', 'd', 'l']);
    function nameKey(key) {
        return key.split(' ').filter((t) => !NAME_DROP.has(t)).join(' ');
    }

    // Sections révolutionnaires (1790-1811) -> quartier de 1811 qui leur a succédé
    // (même territoire). Les registres citent souvent encore l'ancien nom.
    // Clés et valeurs passées par streetKey().
    const SECTION_TO_QUARTIER = {
        'plantes': 'jardin du roi', 'jardin des plantes': 'jardin du roi', 'sans culottes': 'jardin du roi', 'saint victor': 'jardin du roi',
        'pantheon': 'saint jacques', 'pantheon francais': 'saint jacques',
        'finistere': 'saint marcel',
        'theatre francais': 'ecole de medecine', 'marseille': 'ecole de medecine',
        'thermes': 'sorbonne', 'thermes de julien': 'sorbonne',
        'mutius scaevola': 'luxembourg',
        'pont neuf': 'palais de justice', 'henri iv': 'palais de justice',
        'fidelite': 'hotel de ville', 'maison commune': 'hotel de ville',
        'fraternite': 'ile saint louis',
        'unite': 'monnaie', 'quatre nations': 'monnaie',
        'fontaine de grenelle': 'saint thomas d aquin', 'grenelle': 'saint thomas d aquin',
        'ouest': 'faubourg saint germain', 'croix rouge': 'faubourg saint germain',
        'indivisibilite': 'marais', 'place des vosges': 'marais',
        'montreuil': 'faubourg saint antoine',
        'droits de l homme': 'marche saint jean',
        'homme arme': 'mont de piete',
        'reunion': 'sainte avoie', 'sainte avoye': 'sainte avoie',
        'gravilliers': 'saint martin des champs',
        'amis de la patrie': 'porte saint denis',
        'bon conseil': 'montorgueil',
        'bondy': 'porte saint martin',
        'nord': 'faubourg saint denis', 'faubourg du nord': 'faubourg saint denis',
        'museum': 'louvre',
        'halle aux bles': 'banque de france', 'halle au ble': 'banque de france',
        'gardes francaises': 'saint honore',
        'contrat social': 'saint eustache',
        'guillaume tell': 'mail',
        'brutus': 'montmartre', 'moliere et lafontaine': 'montmartre',
        'poissonniere': 'faubourg poissonniere',
        'mont blanc': 'chaussee d antin',
        'lepeletier': 'feydeau',
        'butte des moulins': 'palais royal', 'montagne': 'palais royal',
        'piques': 'place vendome',
        'republique': 'roule',
        'quinze vingt': 'quinze vingts'
    };

    // Quartier cité dans un domicile -> clé du quartier de 1811 (celle des
    // quartiers Vasserot passés par streetKey), ou le texte normalisé tel quel.
    function quartierKey(text) {
        const k = streetKey(text).replace(/^(section|quartier|division)( de la| du| des| de)? /, '');
        return SECTION_TO_QUARTIER[k] || k;
    }

    // "26 bis" -> "26bis"
    function numKey(digits, suffix) {
        return String(parseInt(digits, 10)) + (suffix ? suffix.toLowerCase().replace(/^b$/, 'bis') : '');
    }

    /*
     * "19, rue du Bon Puits (Plantes)" ->
     *   { num: "19", numBase: 19, street: "rue du Bon Puits", key: "rue du bon puits", quartier: "Plantes" }
     * Renvoie null (vide / pas une adresse), { outsideParis: true } ("[Commune (Dépt)]"),
     * ou un objet avec num = null quand le domicile n'a pas de numéro.
     */
    function parseDomicile(domicile) {
        if (!domicile) return null;
        const trimmed = String(domicile).trim();
        if (!trimmed) return null;
        if (trimmed.startsWith('[')) return { outsideParis: true };
        if (NON_ADDRESS_RE.test(trimmed)) return null;

        let num = null;
        let numBase = null;
        let rest = trimmed;
        const m = trimmed.match(/^(\d+)\s*(bis|ter|quater|b)?\b\s*(?:(?:et|&|-)\s*\d+\s*(?:bis|ter|quater)?\b)?\s*,?\s*/i);
        if (m) {
            num = numKey(m[1], m[2]);
            numBase = parseInt(m[1], 10);
            rest = trimmed.slice(m[0].length);
        }

        let quartier = '';
        const paren = rest.indexOf('(');
        if (paren !== -1) {
            quartier = rest.slice(paren + 1).replace(/\).*$/, '').trim();
            rest = rest.slice(0, paren);
        }
        const comma = rest.indexOf(',');
        if (comma !== -1) {
            if (!quartier) quartier = rest.slice(comma + 1).trim();
            rest = rest.slice(0, comma);
        }
        const street = rest.replace(/\s+/g, ' ').trim();
        const key = streetKey(street);
        if (!coreKey(key)) return null;
        return { num, numBase, street, key, quartier };
    }

    // "12/10/1809" -> 1809
    function yearOf(dateStr) {
        const m = String(dateStr || '').match(/(1[78]\d\d)\s*$/);
        return m ? parseInt(m[1], 10) : null;
    }

    function inPeriod(entry, year) {
        if (year == null) return true;
        return (entry.du == null || year >= entry.du) && (entry.au == null || year <= entry.au);
    }

    /*
     * Position validée d'un domicile à une date donnée, ou null.
     * geo = contenu de Data/adresses_geocodees.json ; parsed = parseDomicile().
     * Un numéro "26bis" absent retombe sur "26" (même maison ou la voisine).
     *
     * Rues homonymes (deux « rue du Paon ») : chaque position porte alors
     * `q` (quartiers cités qui la désignent) et l'une d'elles `defaut: true`
     * (domicile sans quartier ou avec un quartier non rattaché).
     */
    function lookup(geo, parsed, year) {
        if (!geo || !geo.rues || !parsed || !parsed.num) return null;
        const rue = geo.rues[parsed.key];
        if (!rue || rue.statut !== 'valide' || !rue.numeros) return null;
        const candidates = rue.numeros[parsed.num] || (parsed.numBase != null ? rue.numeros[String(parsed.numBase)] : null);
        if (!candidates) return null;
        const inTime = candidates.filter((e) => inPeriod(e, year));
        if (!inTime.length) return null;
        let hit = inTime[0];
        if (inTime.some((e) => e.q)) {
            const qk = parsed.quartier ? quartierKey(parsed.quartier) : '';
            hit = (qk && inTime.find((e) => e.q && e.q.includes(qk))) || inTime.find((e) => e.defaut) || null;
        }
        return hit ? { lon: hit.lon, lat: hit.lat, src: hit.src, label: rue.label || parsed.street } : null;
    }

    window.PitieAdresses = { streetKey, coreKey, nameKey, quartierKey, parseDomicile, yearOf, lookup, inPeriod };
})();
