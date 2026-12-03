import json
from collections import Counter

with open("../../semana1/taller/informe_c1.json", encoding="utf-8") as f:
    d = json.load(f)

if isinstance(d, dict) and "resumen" in d:
    print("Resumen Semana 1:", d["resumen"])
else:
    items = d if isinstance(d, list) else d.get("resultados", list(d.values()))
    print("Total Semana 1:", len(items))
    if items and isinstance(items[0], dict):
        for k, v in items[0].items():
            if isinstance(v, (str, bool)) and k not in ("id", "enunciado", "respuesta", "error", "detalle"):
                print(k, dict(Counter(x.get(k) for x in items)))
