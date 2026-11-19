# paso1_verificar.py  ---  preguntarle a Isabelle por dos demostraciones del ejercicio 1
# Uso:  python3 paso1_verificar.py
import json, os
from revisar import revisar

AQUI = os.path.dirname(os.path.abspath(__file__))
p = json.load(open(os.path.join(AQUI, "..", "..", "Recursos", "benchmark_R1.json"), encoding="utf-8"))[0]
print(p["enunciado"], "\n")

buena = 'proof -\n  show "q" using 1 2 by (rule mp)\nqed'
mala  = 'proof -\n  show "q" using 2 1 by (rule mp)\nqed'      # las hipotesis al reves
auto  = 'using assms by auto'                                  # correcta, pero no es deduccion natural

for nombre, prueba in [("buena", buena), ("mala", mala), ("auto", auto)]:
    v = revisar(p, prueba)                                     # <- aqui decide Isabelle
    print(f"--- {nombre}: {v['resultado'].upper()}  ({v.get('segundos', 0)} s)")
    print(prueba)
    if v.get("detalle"):
        print("   detalle:", v["detalle"].replace("\n", "\n            "))
    print()
