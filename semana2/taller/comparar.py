import json
from collections import Counter

def resumen(ruta, titulo):
    with open(ruta, encoding="utf-8") as f:
        d = json.load(f)
    items = d if isinstance(d, list) else d.get("resultados", list(d.values()))
    print(f"=== {titulo} (Total: {len(items)}) ===")
    if items and isinstance(items[0], dict):
        if "estado" in items[0]:
            for k, v in Counter(x["estado"] for x in items).items():
                print(f"  {k}: {v}")
        else:
            for k, v in items[0].items():
                if isinstance(v, bool):
                    print(f"  {k}: {sum(1 for x in items if x.get(k))}")

resumen("../../semana1/taller/informe_c1.json", "Semana 1 (Línea base)")
resumen("informe_c2.json", "Semana 2 (Configuración 2)")
