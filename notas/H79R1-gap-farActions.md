# H79-R1 — análise de `gap_farActions`

Caso aberto: payoff limitado (`|x| ≤ X` q.c.) e `RouteF` falso. Lean correspondente:
`HolmstromProofs/H79R1FarActions.lean`.

Legenda de status: **[provado em Lean]** (compilado, sem `sorry`), **[lido no código]**,
**[hipótese]** (argumento no papel, não formalizado).

## 1. Onde `RouteF` entra na prova da referência [lido no código]

`far_excluded` (`NonseparableBestResponse.lean:413`) mostra que, para `t` pequeno, nenhuma ação
`b` com `|b − a| ≥ ρ` vira melhor resposta ao contrato perturbado. `RouteF` só é usada no ramo
`b ≥ a + ρ`, para obter `|∂H/∂w (w, b)| ≤ L` em `w ∈ [c, d + n + 2]`. Esse limite entra em
`delta_abs_le`: o ganho de utilidade que a perturbação dá na ação `b` é no máximo `t·C·L`. O ramo
`b ≤ a − ρ` usa `far_below` e dispensa `RouteF`.

`best_response`, `dominates_caseA` e `dominates_caseC` recebem `hRF` como argumento explícito.
Para trocar `RouteF` por outra condição é preciso reescrever `far_excluded` e copiar essa cadeia.

## 2. Caracterização: `¬RouteF` ⇔ utilidade → −∞ nas ações distantes [provado em Lean]

`routeF_of_farUtilityBoundedBelow` prova que `RouteF a` vale sempre que `H` é limitada
inferiormente nas ações `b ≥ a + ρ`, em todo intervalo limitado de riqueza
(`FarUtilityBoundedBelow`). O argumento:

- **Limite superior de graça.** `H(w, b) ≤ H(w, a) ≤ T`, por monotonicidade na ação e
  continuidade de `H(·, a)` num compacto.
- **Derivada entre diferenças unitárias.** Pela concavidade (`deriv_bounds`):
  `H(w+1,b) − H(w,b) ≤ ∂H/∂w (w,b) ≤ H(w,b) − H(w−1,b)`.
- **Conclusão.** Com `B ≤ H ≤ T`, segue `|∂H/∂w| ≤ T − B`.

Pela contrapositiva (`not_farUtilityBoundedBelow_of_not_routeF`), o caso aberto é exatamente
aquele em que a utilidade do agente vai a `−∞` em alguma riqueza limitada, ao longo de ações cada
vez mais altas. É o que acontece no exemplo `H(w,b) = −exp(b(1−w)) − b`.

**Proposta alternativa** (`of_boundedPayoff_of_farUtilityBoundedBelow`): R1 com payoff limitado e
`FarUtilityBoundedBelow`. Ela cobre, por exemplo, `A` ilimitado com `H(w,b) = U(w) − V(b)` e `V`
limitado, ou `A` com máximo. Essas hipóteses **não** estão no artigo. É uma condição primitiva
sobre preferências que substitui uma condição sobre derivadas.

## 3. Lema do envelope [provado em Lean]

`H_shift_le`: para `b' ≤ b` em `A` e `|τ| ≤ ε`,
`H(w + τ, b) ≤ H(w, b') + ε·|∂H/∂w (w, b')|`.

**Por que não basta sozinho [hipótese].** Integrando contra a densidade de `b`, o lado direito
vira `E_b[H(s, b')] + ε·L'`. Esse é o payoff da escolha "mista": custo de esforço de `b'` com a
distribuição de `b`. No caso separável, isso é `E_b U(s) − V(b')`, que pode superar `EU(a)`. O lema
ainda serve para controlar ações distantes **intermediárias** por uma ação fixa, mas não fecha o
caso sozinho.

## 4. Esboço de prova com perturbação de sinal restrito [hipótese]

Sejam `T` um limite superior de `H(·, b)` na faixa de riqueza, `p_b = P_b(s ≤ w* − δ)`, e `η` uma
perturbação limitada (`|η| ≤ K`) cuja **parte positiva fica só nos estados com `s ≥ w*`**.

1. **Concavidade.** `H(s + tη, b) ≤ H(s, b) + tη·H_w(s, b)`, e a parte negativa de `η` só reduz
   o lado direito. Logo `EU_{s+tη}(b) ≤ EU_s(b) + tK·H_w(w*, b)`, porque `H_w(s,b) ≤ H_w(w*,b)`
   quando `s ≥ w*`.
2. **Derivada pela queda de utilidade.** `H_w(w*, b) ≤ (H(w*, b) − H(w*−δ, b))/δ ≤ (T − H(w*−δ, b))/δ`.
3. **Utilidade esperada baixa.** `EU_s(b) ≤ p_b·H(w*−δ, b) + (1 − p_b)·T`, logo
   `−H(w*−δ, b) ≤ (T − EU_s(b))/p_b`.
4. **Junção.** Se `p := inf_{b ≥ a+ρ} p_b > 0` e `C = K/δ`:
   `EU_{s+tη}(b) ≤ (1 − tC/p)·EU_s(b) + tC·T·(1 + 1/p)`.
   Com `hsep`, `EU_s(b) ≤ EU_s(a) − δ₀`. Para `t → 0`, o lado direito tende a
   `EU_s(a) − δ₀`, **uniformemente em `b`**, enquanto `EU_{s+tη}(a) → EU_s(a)`. Então as ações
   distantes ficam excluídas **sem `RouteF`**.

Intuição: onde `∂H/∂w` explode, a própria utilidade explode para baixo mais depressa, e é a
massa nos estados de pagamento baixo que absorve o ganho da perturbação.

**O que falta verificar:**

- **(a)** A perturbação que melhora o principal na prova de R1 (informatividade, conjunto bom
  `auxR1Good`) pode ser localizada em estados com `s ≥ w*`, isto é, a informatividade tem massa
  ali. Isso pede `ν{y informativo, s(x) ≥ w*} > 0` para algum `w*` com
  `P_b(s ≤ w* − δ)` limitada inferiormente.
- **(b)** O caso **`p = 0`**: ações distantes que levam a probabilidade dos pagamentos baixos a
  zero. É aí que se deve procurar um contraexemplo a R1. Um candidato: `H` do tipo
  `−exp(b(1−w))` com `f(·, b)` concentrando massa nos `x` mais altos quando `b → ∞`, e
  informatividade só nesses `x`.
- **(c)** A perturbação da referência (`auxGenPert` sobre `auxR1Shadow`) talvez não seja
  literalmente `s + tη`. Antes de formalizar, conferir a forma exata em
  `NonseparableBestResponse.lean`.

## 5. Próximos passos

1. Ler `auxGenPert` / `auxR1Shadow` e o conjunto bom para decidir (a) e (c).
2. Se (a) vale em geral: formalizar o passo 4 como `far_excluded'` e copiar a cadeia
   `best_response` → `dominates_caseA/C` → `of_routeFacts'`.
3. Se não vale: tentar montar o contraexemplo de (b) em Lean, como em `H79R1RouteF.lean`.
