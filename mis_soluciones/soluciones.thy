theory soluciones
  imports Main
begin

fun potencia :: "nat ⇒ nat ⇒ nat" where
  "potencia x 0 = 1" |
  "potencia x (Suc n) = x * potencia x n"

lemma potencia_cero: "potencia x 0 = 1"
  by simp

lemma potencia_uno: "potencia x 1 = x"
  by simp

lemma potencia_uno_base: "potencia 1 n = 1"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by simp
qed

lemma potencia_suma: "potencia x (m + n) = potencia x m * potencia x n"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  then show ?case by simp
qed

lemma potencia_producto: "potencia (x * y) n = potencia x n * potencia y n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp add: algebra_simps)
qed

end