(* Duplica --- ejemplo minimo de una formalizacion: archivo de ENUNCIADOS.
   Solo para practicar comparar_enunciados.py y construir_benchmark.py.
   La de su equipo debe tener al menos 8 ejercicios y dos [***]. *)

theory Duplica_enunciados
  imports Main
begin

text \<open>duplica xs repite cada elemento de xs: duplica [a,b] = [a,a,b,b].\<close>

fun duplica :: "'a list \<Rightarrow> 'a list" where
  "duplica [] = []"
| "duplica (x # xs) = x # x # duplica xs"

value "duplica [a, b]"

text \<open>Ejercicio 1 [*]. duplica duplica la longitud.\<close>
lemma ejercicio_1: "length (duplica xs) = 2 * length xs"
  oops

text \<open>Ejercicio 2 [*]. duplica distribuye sobre la concatenacion.\<close>
lemma ejercicio_2: "duplica (xs @ ys) = duplica xs @ duplica ys"
  oops

text \<open>Ejercicio 3 [**]. duplica no agrega ni quita elementos distintos.\<close>
lemma ejercicio_3: "set (duplica xs) = set xs"
  oops

end
