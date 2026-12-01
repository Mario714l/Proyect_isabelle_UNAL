(* Duplica --- ejemplo minimo de una formalizacion: archivo de SOLUCIONES.
   Mismos nombres de lema que Duplica_enunciados.thy, todo demostrado. *)

theory Duplica_soluciones
  imports Main
begin

text \<open>duplica xs repite cada elemento de xs: duplica [a,b] = [a,a,b,b].\<close>

fun duplica :: "'a list \<Rightarrow> 'a list" where
  "duplica [] = []"
| "duplica (x # xs) = x # x # duplica xs"

value "duplica [a, b]"

text \<open>Ejercicio 1 [*]. duplica duplica la longitud.\<close>
lemma ejercicio_1: "length (duplica xs) = length xs + length xs"
  by (induct xs) auto

text \<open>Ejercicio 2 [*]. duplica distribuye sobre la concatenacion.\<close>
lemma ejercicio_2: "duplica (xs @ ys) = duplica xs @ duplica ys"
  by (induct xs) auto

text \<open>Ejercicio 3 [**]. duplica no agrega ni quita elementos distintos.\<close>
lemma ejercicio_3: "set (duplica xs) = set xs"
  by (induct xs) auto

end
