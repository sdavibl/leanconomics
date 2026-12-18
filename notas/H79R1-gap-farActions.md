# H79-R1 — análise de `gap_farActions`

Caso aberto inicial: payoff limitado (`|x| ≤ X` q.c.) e `RouteF` falso; desde a seção 14,
qualquer payoff com `RouteE` e `RouteI`. Lean correspondente: `HolmstromProofs/H79R1FarActions.lean`
e os arquivos `H79R1*.lean` citados em cada seção; a árvore final está em `HolmstromProofs/H79R1.lean`.

Legenda de status: **[provado em Lean]** (compilado, sem `sorry`), **[lido no código]**,
**[hipótese]** (argumento no papel, não formalizado).

> **Estado atual (10:56 de 17/12; revisão integral; resumo atualizado às 01:09 de 18/12).** A
> nota é um registro cronológico, e as seções antigas descrevem a árvore como estava na hora
> indicada. Onde algo foi superado, há uma nota de atualização no próprio lugar. Resumo do
> estado final:
>
> - **Escopo.** Começou com payoff limitado; desde a seção 14 cobre qualquer payoff, desde que
>   `RouteE` e `RouteI` valham.
> - **Árvore de `valuable_of_informative_candidate`** (mesmo enunciado da referência). Com `RouteE`
>   e `RouteI`: `of_routeFacts` se `RouteF` vale; senão, a cadeia `gap_farActions` →
>   `gap_cliffAboveMinPay` → `gap_noSafeBand` → `gap_highActionsAttractive` →
>   `gap_payTouchesCliff` → `gap_temptationUnbounded` → `gap_noConeDirection` →
>   `gap_noConeFirstBest`, toda provada por casos (seções 9–16). Sem uma das rotas:
>   `gap_noRouteFacts`, provado por casos (seção 17).
> - **Três folhas com `sorry`:** `gap_knifeEdge` (seção 24; desde 01:09 de 18/12 substitui
>   `gap_temptationOutrunsSlack`, que às 00:09 substituíra `gap_stableSpanned`, que às 23:56 de
>   17/12 substituíra `gap_noConeCover`; as três passaram a ser provadas por casos),
>   `gap_routeIDegenerate` (artefato da convenção `∫ = 0` do Mathlib; seções 17–18) e
>   `gap_noRouteE` (seção 17).
> - **Corolários sem `sorry`** (propostas alternativas): `…_of_routeFacts_of_majorant`,
>   `…_of_payoffUI_of_majorant` (seções 16.13, 18), `…_of_routeFacts_of_stableProfile`
>   (seção 21), `…_of_routeFacts_of_slack` (seção 22) e `…_of_routeFacts_of_notKnife` (seção 24).
>   Com dívida só em `gap_knifeEdge`: `…_of_routeFacts` e `…_of_payoffUI`. As dependências foram
>   checadas mecanicamente (seções 19.4, 21.4, 22.4 e 24.5).
> - **Equivalências** (seção 19): sob as hipóteses da referência, `RouteI ⇔
>   PrincipalIntegrableNear` [provado em Lean]. Com `H_w ≥ 0`, `RouteE ⇒ UtilityUpperTailUI`
>   [não verificado em Lean]. Logo o corolário do majorante equivale ao da quarta testemunha. O
>   ganho sobre `PayoffUINear` é real (exemplo `esModel`, seção 19.3).
> - **Núcleo `gap_noConeCover` no papel** (seção 20, 11:16). Mantendo o sinal na cota tangente,
>   obtém-se um cone `K_θ` maior que todos os cones antigos. Com isso, o núcleo fecha no papel
>   quando a tentação cresce com perfil estável e razão assintótica função de `x`, o que inclui o
>   mecanismo da seção 15. Sobram dois candidatos a falha de R1 na versão formal, nenhum
>   contraexemplo: a restrição ativa "no infinito" com `μ = 0`, e a tentação errante.
> - **Perfil estável em Lean** (seção 21, 23:56). Expansão com sinal, alternativa de quatro
>   funcionais e Borch global pelo caso C: um perfil de tentação estável **não gerado** por `f_a`,
>   `f_a' + κ f_a` e `mrs·f_a` fecha R1 [provado em Lean]. Sobram a tentação errante e a tentação
>   alinhada (todo perfil estável gerado); para perfis só de `x`, a alinhada é uma regra de Borch
>   modificada.
> - **Tentação limitada pela folga** (seção 22, 00:09 de 18/12). Se a tentação integrada das
>   ações altas é `O(EU_s(a) − EU_s(b))`, toda direção limitada exclui as ações distantes, e a
>   tricotomia da referência fecha R1 [provado em Lean]. Generaliza a tentação integrada limitada
>   (seção 15) e o passo 1 da seção 21.6. Sobra a tentação que cresce mais rápido que a folga.
> - **Perfil estável com resto da ordem da folga** (seção 23, 00:22 de 18/12). O resto do perfil
>   estável pode crescer como a folga, não só ficar limitado; o perfil nulo é a seção 22
>   [provado em Lean].
> - **Mover a ação sem Borch** (seção 24, 01:09 de 18/12). Um perfil estável gerado fecha
>   movendo a ação para cima ou para baixo, salvo num fio da navalha em que o coeficiente de
>   `f_a' + κ f_a` fica entre `min(Rc, RB)·|γ₃|` e `max(Rc, RB)·|γ₃|` [provado em Lean]. No
>   papel, esse fio da navalha é exatamente o sistema de KKT do problema com `y` quando há uma
>   restrição de incentivo ativa "no infinito" (seção 24.8): ali `y` tem valor zero em primeira
>   ordem, e é onde R1 poderia falhar na versão formal.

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

## 5. Próximos passos (versão de 19:29, substituída pela seção 8)

1. Ler `auxGenPert` / `auxR1Shadow` e o conjunto bom para decidir (a) e (c).
2. Se (a) vale em geral: formalizar o passo 4 como `far_excluded'` e copiar a cadeia
   `best_response` → `dominates_caseA/C` → `of_routeFacts'`.
3. Se não vale: tentar montar o contraexemplo de (b) em Lean, como em `H79R1RouteF.lean`.

## 6. Como a referência perturba o contrato [lido no código]

- **Perturbação em utilidade.** `auxGenPert` (`SharingRulePerturbation.lean:41`) define
  `σ_t(x,y) = H(·,a)⁻¹(H(s(x),a) + t·η(x,y))`. Ou seja, a perturbação é feita em utilidade na
  ação `a`, não em dinheiro. Isso resolve o ponto (c) da seção 4.
- **Conjunto bom `n`** (`auxGenGood`, com `K = n+1`): `|x| ≤ K`, `s(x) ≥ c + 1/K`,
  `s(x) + 1/K ≤ d + x`, `∂H/∂w (s + 1/K, a) ≥ 1/K`, além de controles da taxa marginal de
  substituição e da expansão de `f`. Fora dele, `η = 0` e `σ_t = s`. Dentro dele,
  `|σ_t − s| ≤ K·|t|·C` (`pert_diff_bound`).
- **Origem de `η`.** Vem de `trichotomy` (`NonseparableTrichotomy.lean:134`): é limitada, tem
  suporte no conjunto bom e satisfaz três condições lineares (utilidade em `a` > 0, condição de
  primeira ordem = 0, custo do principal < 0). Essas condições saem de `¬(16)`, isto é, da
  informatividade.
- **Por que só as ações acima precisam de `RouteF`.** `far_below` já usa uma cota pela queda
  de utilidade, `EU_s(a) − H(c,a)`: para `b < a` vale `H(·,b) ≥ H(·,a) ≥ H(c,a)`. Para `b > a`
  não existe essa cota inferior, e é só nesse lado que `RouteF` faz falta.
- **Contratos ficam na faixa `[c, d+x]`** (`InClass`). Os valores de `H` abaixo de `c` nunca
  entram na utilidade esperada.

## 7. Caracterização refinada: o "penhasco" [hipótese, partes fáceis de formalizar]

1. **Ações distantes num intervalo limitado não dão problema.** Se `¬RouteF`, `A` não tem
   máximo. Para `b ∈ [a+ρ, B]` existe `B' ∈ A` com `B' ≥ B`, e então `H(w,b) ≥ H(w,B')`. A
   utilidade fica limitada inferiormente e, pelo argumento de `routeF_of_farUtilityBoundedBelow`,
   as derivadas ficam limitadas. O problema está só em `b → sup A`.
2. **Limite.** `H_∞(w) = lim_{b → sup A} H(w,b) ∈ [−∞, ∞)` existe por monotonicidade e é
   côncava onde é finita. Como `H` cresce em `w`, o domínio onde `H_∞` é finita é um intervalo
   `[w_∞, ∞)` ou `(w_∞, ∞)`; `w_∞` é o **penhasco**. Em todo compacto dentro de `(w_∞, ∞)` vale
   `H(·,b) ≥ H_∞ > −∞`, logo as derivadas ficam uniformemente limitadas (mesmo lema, com passo
   `γ` no lugar de `1`).
3. **Penhasco em `c` ou abaixo dele: o caso fecha.** Os pagamentos perturbados no conjunto bom
   ficam em `[c + 1/(2K), d + K + 1]` para `t` pequeno. Se `H_∞(w) > −∞` para todo `w > c`, a
   cota de derivada de que `far_excluded` precisa vale nesse intervalo (não precisa valer em
   `[c, …]`, como pede `RouteF`). Então `far_excluded` passa sem `RouteF`. Condição econômica:
   **para cada riqueza acima do pagamento mínimo `c`, a utilidade do agente fica limitada
   inferiormente em todas as ações.** No exemplo `−exp(b(1−w)) − b`, com `c = 0`, o penhasco
   está em `w = 1 > c`, e por isso o exemplo escapa.
4. **Penhasco acima de `c`.** Dividimos os estados do conjunto bom em seguros
   (`s ≥ w_∞ + γ`) e de penhasco (`s < w_∞ + γ`).
   - **(i) A informatividade aparece nos estados seguros** (`(16)` falha restrita a eles). A
     tricotomia roda com `η` suportada nos estados seguros e o item 3 se aplica.
   - **(ii) A informatividade só aparece nos estados de penhasco.** Basta `η ≤ 0` ali (cortar
     pagamento nesses estados nunca atrai uma ação distante). Pelo lema de Farkas, isso só falha
     se uma versão **unilateral** de `(16)` valer nos estados de penhasco.
   - **(iii) Todo pagamento abaixo do penhasco** (`sup s < w_∞`). Então
     `EU_σ(b) ≤ H(sup s + τ, b) → −∞`, e as ações distantes são excluídas trivialmente.
5. **Por que o sinal importa (mecanismo de falha).** Uma ação distante `b` põe massa `ε_b`
   num estado de penhasco cuja utilidade é `≈ −1/ε_b`. Se `η > 0` ali, deslocar a riqueza em
   `τ` multiplica essa utilidade por `e^{−bτ}` (no tipo exponencial). Com isso a ação recupera
   quase toda a perda e pode virar melhor resposta para todo `t > 0`. É exatamente o que impede
   `RouteF` de valer.

**Resíduo verdadeiramente aberto:** o penhasco fica acima de `c`, a informatividade só aparece
em estados de penhasco e só com o sinal errado (item 4-ii). Mesmo aí isso não refuta R1: um
contraexemplo teria de excluir **todo** contrato dominante, não só esta família de perturbações.

## 8. Plano de formalização

**Status (20:00):** os itens 2–4 estão provados em `HolmstromProofs/H79R1Cliff.lean`
[verificado com `lake build`]. O item 1 não foi necessário. Resta o caso "penhasco acima de `c`"
(`gap_cliffAboveMinPay`).

1. `routeF_of_boundedRange`: o item 7.1 em Lean (fácil, reaproveita `deriv_bounds`).
2. `CliffAtOrBelowMinPay M := ∀ w > M.c, ∃ B, ∀ b ∈ M.A, B ≤ M.H w b`, e a cota de derivada
   em `[c + γ, m]` para ações distantes (fácil).
3. Variantes de `pert_diff_bound`/`delta_abs_le`/`far_excluded` com a cota só em
   `[c + 1/(2K), d + K + 1]`, e cópias de `best_response`, `dominates_caseA/C` e `of_routeFacts`
   que recebem essa cota no lugar de `hRF`. **Custo:** são longas (`dominates_caseA` tem cerca de
   400 linhas). A cópia com alteração é duplicação necessária e deve ser sinalizada assim.
4. Com isso, `gap_farActions` fica dividido em "penhasco ≤ `c`" (provado) e "penhasco > `c`"
   (o resíduo da seção 7.4).

## 9. Penhasco acima de `c`: faixa segura informativa [provado em Lean, 20:23]

**Observação que corrige a seção 7.** O critério certo não é "utilidade limitada
inferiormente", e sim **derivada limitada**. No exemplo `H(w,b) = −exp(b(1−w)) − b`, a utilidade
vai a `−∞` em **toda** riqueza (por causa do termo `−b`), mas `∂H/∂w = b·exp(b(1−w))` é limitada
por 2 em toda faixa `w ≥ 3/2` (`exModel_routeFOn`, provado). Logo, o que importa é onde a derivada
explode, e não onde a utilidade explode.

**O que a prova usa.** O ganho que a perturbação dá ao agente numa ação distante só envolve
`∂H/∂w` nos pagamentos dos estados em que `η ≠ 0`. A distância `|σ_t − s|` é no máximo
`K·|t|·C`, que vai a zero com `t`. Por isso basta:

- **um conjunto mensurável `S` de estados** cujo pagamento fica numa faixa `[u, v]`;
- **`RouteF` em `[u − δ, v + δ]`** (`lcRouteFOn`);
- **(16) falso em `S`:** o sinal é informativo ali (medida `ν` restrita a `S`);
- **taxa marginal de substituição (TMS):** se ela é constante q.c. em `S`, é constante q.c. em
  toda parte. Essa condição só serve para cair no caso C da referência.

Isso é `SafeInformativeBand`. A tricotomia da referência (`aux_r1_trichotomy`) é genérica na
medida, então basta aplicá-la a `ν.restrict S` e estender `η` por zero fora de `S`
(`lcb_trichotomy`). `lcb_far_excluded` exclui as ações distantes, e `lc_dominates_caseA/C`
(seção 8) fecham. Resultado: `of_boundedPayoff_of_safeBand` (**proposta alternativa**) e o
`gap_cliffAboveMinPay` provado por casos.

**Resíduo (`gap_noSafeBand`).** Pagamento limitado, `¬RouteF`, penhasco acima de `c` e nenhuma
faixa segura informativa. Isso acontece em dois casos:

- **(a)** A informatividade só aparece em pagamentos onde `∂H/∂w` explode ao longo das ações
  distantes. No exemplo, isso significa estados com `s ≤ 1`.
- **(b)** A TMS é constante na faixa informativa, mas não globalmente.

O caso (a) é o da seção 7.5, o do sinal errado: só uma perturbação com `η ≤ 0` nesses estados
(Farkas) evitaria o problema, e isso exige reescrever a tricotomia para um cone em vez de um
espaço linear.

## 10. Sem faixa segura: ação alta pouco atraente [provado em Lean, 20:38]

**Rota mais simples que o cone.** Com payoff limitado (`|x| ≤ X`), todo contrato da classe paga em
`[c, d + X]`. Suponha que exista uma ação `B ≥ a` tão custosa que nem o melhor pagamento dessa
faixa dê ao agente `EU_s(a)` (`HighActionUnattractive`). Então:

- **Ações `b ≥ B`:** para qualquer contrato perto de `s`, `EU_σ(b) ≤ max_w H(w, B) < EU_s(a)`,
  porque `H` cai com a ação e `f(·, b)` integra 1.
- **Ações `b ∈ [a + ρ, B)`:** `H(·, b)` fica entre `H(·, B)` e `H(·, a)`, logo é limitada nos
  intervalos limitados de riqueza, e a derivada fica limitada (`deriv_bounds`). Aí vale a cota
  de `delta_abs_le` da própria referência.

Não é preciso `RouteF`, nem saber onde o sinal é informativo: a tricotomia original da referência
serve sem restrição (`lch_far_excluded`, `lch_dominates`,
`of_boundedPayoff_of_highActionUnattractive`, **proposta alternativa**).

**O exemplo inteiro fica coberto.** Em `H(w,b) = −exp(b(1−w)) − b` vale `H(w, B) ≤ −B`, então
qualquer `B > −EU_s(a)` serve (`exH_highActionUnattractive`, provado). O caso (a) da seção 9, com
informatividade só em `s ≤ 1`, deixa de ser problema nesse exemplo.

**Resíduo (`gap_highActionsAttractive`).** Payoff limitado e `¬RouteF`, com o penhasco acima de
`c` e sem faixa segura informativa. Além disso, **toda** ação alta continua atraente com algum
pagamento da faixa: `max_{w ∈ [c, d+X]} H(w, b) ≥ EU_s(a)` para toda `b ≥ a`. Então, no
limite `b → sup A`:

- **(i)** a utilidade nos pagamentos altos não cai abaixo de `EU_s(a)`, ou seja, o esforço fica
  quase sem custo para quem ganha bem;
- **(ii)** `∂H/∂w` explode em algum pagamento `≥ c`.

Um modelo assim existe no papel: é a família "tangente + raiz quadrada" da seção 7, em que
`H(·, b)` converge a uma função côncava finita só à direita de um ponto. Ali, uma perturbação que
aumenta o pagamento perto do penhasco pode atrair ações cada vez mais altas. Fechar esse caso
exige a tricotomia em cone, isto é, perturbações com sinal restrito nos estados de penhasco. Se
nem isso bastar, é aí que mora um eventual contraexemplo a R1.

## 11. Ações altas atraentes: teto de `s` e análise do resíduo [20:56]

### 11.1 Generalização provada: só o teto de `s` importa

A condição da seção 10 olhava a faixa inteira `[c, d + X]` da classe. Mas o contrato perturbado
fica a `K·|t|·C` de `s`, então só importam os pagamentos até o teto de `s` (mais uma margem que
vai a zero com `t`). Nova condição `PayCeilingUnattractive`: existe `S` com `s ≤ S` q.c. e uma
ação `B ≥ a` com `H(w, B) < EU_s(a)` para todo `w ∈ [c, S]`. A margem vem da continuidade de
`H(·, B)` em `S` e da compacidade de `[c, S]`.

- `lch_far_excluded'`: exclusão das ações distantes **sem payoff limitado** (só usa o teto).
- `lch_dominates` (agora com `RouteE`, `RouteI` e o teto) e `of_boundedPayoff_of_payCeiling`
  (**proposta alternativa**) provados, sem `sorry`.
- A condição antiga implica a nova (`payCeiling_of_highAction`), e o resultado antigo virou
  corolário.
- `gap_highActionsAttractive` agora assume `¬PayCeilingUnattractive`: para **todo** teto `S` de
  `s` e **toda** `B ≥ a`, algum pagamento em `[c, S]` dá ao agente pelo menos `EU_s(a)` em `B`.

### 11.2 Como é o resíduo

Seja `S̄` o supremo essencial de `s` e `H_∞(w) = lim_{B → sup A} H(w, B)` (limite decrescente).
Como `H(·, B)` é contínua e decresce em `B`, o máximo do limite num compacto é o limite dos
máximos. Então o resíduo diz:

- existe `w* ∈ [c, S̄]` com `H_∞(w*) ≥ EU_s(a)`: com pagamentos altos o esforço máximo fica
  quase de graça;
- `RouteF` falha e o penhasco (onde `H_∞` deixa de ser finita) está em `(c, w*]`, logo abaixo do
  teto de `s`;
- o sinal só é informativo, de forma útil, em estados pagos perto ou abaixo do penhasco (senão
  haveria faixa segura).

**A otimalidade de `s` não basta para uma contradição.** O agente prefere `a` sob `s`:
`EU_s(B) = ∫ H(s, B) f_B ≤ EU_s(a)`. Isso é compatível com `H(w*, B) ≥ EU_s(a)`: sob `B` a
distribuição `f_B` põe massa em pagamentos abaixo de `w*`, onde `H(·, B)` despenca.

### 11.3 Por que é difícil: o cone e o obstáculo de Farkas

A perturbação que falha é a que **sobe** o pagamento em estados perto do penhasco: o ganho das
ações altas é `≈ t·η·∂H/∂w(s, B)·f_B`, e `∂H/∂w` explode quando `B → sup A`. A ideia natural é
restringir o sinal: `η ≤ 0` na zona `Z = {s ≤ penhasco + δ}`.

1. **Exclusão.** Se `H(·, b)` for crescente em `w` para **toda** `b` (o modelo só garante
   `∂H/∂w > 0` em `(s, a)`, então seria hipótese nova), baixar o pagamento em `Z` nunca atrai
   ação nenhuma. Fora de `Z` a derivada é limitada uniformemente em `b` (como em `lcRouteFOn`).
   Então a exclusão das ações distantes vale para essas direções.
2. **Tricotomia em cone.** Falta achar `η ≤ 0` em `Z` com `ℓ₁ > 0`, `ℓ₂ = 0`, `ℓ₃ < 0` (ou o caso
   C). Pelo teorema de alternativas (Farkas/Motzkin), isso falha exatamente quando existem
   multiplicadores com a combinação `g = λ₁ f_a + λ₂ (f_a' + κ f) + λ₃ mrs·f` satisfazendo
   `g = 0` fora de `Z` e `g ≥ 0` em `Z`. Em palavras: **(16) vale fora de `Z` e vale "pela
   metade" em `Z`**.

Daí o resíduo se divide em dois:

- **(a′) a versão unilateral de (16) falha em `Z`.** A tricotomia em cone daria a dominação.
  Formalizar isso pede: (i) uma tricotomia em cone no estilo de `aux_r1_trichotomy` (o argumento
  atual usa subespaços; o cone pede separação de convexos em `L¹`/`L^∞`, trabalho grande); (ii) a
  monotonicidade de `H` em `w` para toda ação.
- **(b′) a versão unilateral de (16) vale em `Z`.** Baixar o pagamento perto do penhasco não ajuda
  o principal, e subir atrai ações cada vez mais altas. Nenhuma perturbação local domina. Isso
  **ainda não é um contraexemplo** a R1: R1 pede *algum* contrato dominante, não necessariamente
  perto de `s`. Um contraexemplo exigiria um argumento global sobre todos os contratos da classe.

### 11.4 Leitura econômica

O artigo prova R1 pela abordagem de primeira ordem: o agente responde a uma perturbação pela
condição de primeira ordem, e ações distantes nem entram. A formalização exige melhor resposta de
verdade, e é por isso que as ações distantes aparecem. O resíduo é exatamente onde a abordagem de
primeira ordem pode quebrar depois da perturbação: pagar um pouco mais a quem está perto do
penhasco torna atraente um esforço altíssimo, quase de graça para quem ganha bem. Fechar esse caso
pede hipótese adicional (`RouteF`, faixa segura, teto pouco atraente, todas provadas aqui) ou uma
ideia nova (tricotomia em cone mais um argumento global).

## 12. Um modelo para o resíduo [21:29]

### 12.1 Utilidade (provado em Lean, `H79R1CliffModel.lean`)

    H(w, b) = −exp(−w) − (exp(b(1 − w)) − 2)/b,   A = (1, ∞),   c = 0.

- `∂H/∂w = exp(−w) + exp(b(1−w)) > 0`, `∂²H/∂w² < 0`, e `∂H/∂b = ((1+u)e^{−u} − 2)/b² ≤ −1/b²`
  com `u = b(w−1)`. O termo `+2/b` é o custo do esforço: limitado, mas estritamente crescente.
- Quando `b → ∞`: `H → −exp(−w)` para `w > 1` e `H → −∞` para `w < 1`. O penhasco fica em
  `w = 1 > c`, e o limite é **finito** acima dele.
- Provado para todo modelo com esse `A`, `H` e `c`: as hipóteses de R1 que só envolvem `H`,
  `¬RouteF`, `¬CliffAtOrBelowMinPay`, derivada limitada acima do penhasco (`lcRouteFOn` em
  `[lo, hi]` com `lo ≥ 1`) e `H(w, b) > −exp(−w)` para `w ≥ 1`. Logo o teto de `s` não é pouco
  atraente se todo teto `S` de `s` tem `S ≥ 1` e `EU_s(a) ≤ −exp(−S)`
  (`clModel_not_payCeiling`).
- **Por que a forma exponencial antiga não servia:** com `−exp(b(1−w))` o esforço *melhora* a
  utilidade em salários `> 1`. Para manter `∂H/∂b < 0` o custo precisa crescer pelo menos como
  `(ln b)/e`, e um custo ilimitado torna as ações altas pouco atraentes (seção 10). O fator
  `1/b` na frente da exponencial resolve isso com custo limitado.

### 12.2 Instância numérica (`notas/h79r1_cliff_numeric.py`, fora do Lean)

`x ∈ {0, 10, 20, 30}`, `f(x, b) ∝ exp(2(1 − 1/b)·x/10)`, principal neutro ao risco, `H̄ = 0,3`.
O sinal `y ∈ {0, 1}` é informativo só em `x = 0`. A grade de ações vai até `B_max`, com
otimização não convexa (SLSQP com vários pontos de partida).

| `B_max` | `V_x` | `V_xy` | ganho do sinal | segundo melhor só com `x` |
|---|---|---|---|---|
| 5 | 22,6013 | 22,6065 | 5,2·10⁻³ | `a ≈ 1,72`, `s = (0; 0,64; 1,14; 1,48)` |
| 20 | 22,6013 | 22,6065 | 5,2·10⁻³ | igual |
| 80 | 22,6013 | 22,6065 | 5,2·10⁻³ | igual |

Uma primeira família por mistura (`f = L/b + (1 − 1/b)·H_h`) só implementava ações de canto no
problema só com `x` e foi descartada.

**Leitura.**

1. **O ganho do sinal não muda com `B_max`, e as ações distantes não importam.** O segundo melhor
   paga `s = 0 < 1` no estado baixo, justamente onde o sinal é informativo. Como a inclinação
   exponencial dá massa não desprezível a esse estado em toda ação, a utilidade das ações
   distantes vai a `−∞` para qualquer contrato perto de `s`, e elas ficam excluídas
   trivialmente. R1 vale nessa instância, com ganho estável.
2. **O resíduo não é genérico em modelos discretos.** Num estado informativo, ou o pagamento fica
   estritamente abaixo do penhasco (e as ações distantes que dão massa a ele se excluem sozinhas),
   ou estritamente acima (e há faixa segura). O caso difícil exige um dos dois:
   - pagamento **exatamente** no penhasco, ou se aproximando dele por baixo, num contínuo de estados
     informativos;
   - massa das ações distantes nos estados abaixo do penhasco sumindo **mais rápido que**
     `1/|H(s, b)|`.
3. **Limitação.** `s = c` no estado baixo viola `StrictlyInsideBand`. Uma versão com `c < 0`
   ou com `x` contínuo testaria o caso fiel. O teste é numérico e não prova nada; serve para
   apontar direção.

### 12.3 Próximo passo sugerido

O item 2 sugere **mais um caso fechável**, que ainda não está em Lean. Suponha um conjunto de
estados com pagamento `≤ penhasco − γ`, cuja massa sob as ações distantes não some rápido demais.
Então a utilidade dessas ações vai a `−∞` uniformemente para contratos perto de `s`, e a
exclusão vale. O resíduo encolheria para "pagamento encostando no penhasco nos estados
informativos", que é onde um contraexemplo, se existir, teria de morar. (Feito: seção 13.)

## 13. Massa abaixo do penhasco [provado em Lean, 21:58]

**Condição** (`BelowCliffMass`, em `H79R1BelowCliff.lean`). Existem `S` (teto de `s`), `ε > 0`,
`κ > 0` e `B ≥ a` em `A` tais que, para cada ação `b ≥ B`, há um conjunto mensurável `Z` e números
`w₀, m, T, P` com:

- `s ≤ w₀` q.c. em `Z` e `∫_Z f(·, b) ≥ P ≥ 0`;
- `H(·, b) ≤ m` em `[c, w₀ + ε]` (os pagamentos de `Z` depois da perturbação);
- `H(·, b) ≤ T` em `[c, S + ε]` (todos os pagamentos), com `m ≤ T`;
- `T + (m − T)·P ≤ EU_s(a) − κ`.

**Por que exclui.** Para `σ` a menos de `ε` de `s`, com `q = ∫_Z f(·, b)`:
`EU_σ(b) ≤ m·q + T·(1 − q) = T + (m − T)·q ≤ T + (m − T)·P ≤ EU_s(a) − κ`, enquanto
`EU_σ(a) ≥ EU_s(a) − C|t|`. Entre `a` e `B` vale o mesmo aperto de derivada da seção 10, e abaixo
de `a` o lema `far_below` da referência.

**O que está provado** (sem `sorry`):

- `belowCliffMass_of_payCeiling`: o teto pouco atraente da seção 11 é o caso `Z = ∅`, `m = T`.
- `lcm_far_excluded` e `lcm_dominates`: R1 com `RouteE`, `RouteI` e `BelowCliffMass`, sem payoff
  limitado e sem `RouteF`.
- `of_boundedPayoff_of_belowCliffMass` (**proposta alternativa**, hipótese que não está no
  artigo).
- `clModel_belowCliffMass`: no modelo do penhasco, um conjunto de estados pagos `≤ w₀ < 1` com
  massa `≥ P > 0` a partir de alguma ação dá `BelowCliffMass`. Ali,
  `H(w, b) ≤ (2 − exp(bγ))/b → −∞` com `γ = (1 − w₀)/2`, e `H ≤ 2` em toda parte. Isso vale
  **mesmo com toda ação alta atraente em pagamentos altos**; a instância numérica da seção 12
  está nesse caso, exceto pela banda estrita.
- `gap_highActionsAttractive` agora é provado por casos, e a dívida ficou em
  **`gap_payTouchesCliff`**: além de tudo o que já se assumia, `BelowCliffMass` falha.

**Como é o resíduo agora.** No modelo do penhasco, `¬BelowCliffMass` diz que, ao longo das ações
altas, a massa de **todo** conjunto pago estritamente abaixo do penhasco vai a zero (mais
precisamente: não fica limitada por baixo por nenhum `P > 0`). Em geral, sem um modelo fixo, diz
que nenhum conjunto pago abaixo de algum nível pune as ações altas o bastante. Junto com
`¬SafeInformativeBand`, isso força os estados onde o sinal é útil a ficarem com pagamento
**encostado no penhasco** (ou abaixo dele, mas com massa evanescente sob as ações altas). Um
contraexemplo a R1, se existir, precisa dessa configuração fina.

**Por que não fecha com a mesma ideia.** Se a massa abaixo do penhasco some na velocidade certa,
`m·q` pode ficar limitado, e a perturbação que sobe o pagamento desses estados recupera a
utilidade das ações altas (mecanismo da seção 7.5). A cota uniforme em `t` deixa de existir.

## 14. Payoff ilimitado: razão de verossimilhança limitada [provado em Lean, 22:08]

**Observação estrutural.** O payoff limitado entra na prova só para obter `RouteE` e `RouteI`
(`routeE_of_bounded`, `routeI_of_bounded` da referência). Todos os lemas de ações distantes deste
projeto (`lc_dominates_of_routeFAbove`, `lc_dominates_of_safeBand`, `lch_dominates`,
`lcm_dominates`) recebem as duas rotas como hipótese e nunca usam a cota do payoff de outra
forma: no conjunto bom da perturbação, `|x| ≤ K` vem do próprio conjunto.

**Condição** (`LocalLikelihoodRatioBound`, em `H79R1Unbounded.lean`): existem `r > 0` e `K` com
`f(·, b') ≤ K·f(·, b)` q.c. para todas as ações `b, b'` a menos de `r` de `a`.

- **`RouteI`** (`lcu_routeI`): `|G(x − s)·f(·, b)| ≤ K·|G(x − s)·f(·, a)|`, e o lado direito é
  integrável porque `(s, a)` é viável.
- **`RouteE`** (`lcu_routeE`): numa janela `[a − ρ, a + ρ] ⊆ A`, a monotonicidade em `b` dá
  `H(s, a + ρ) ≤ H(s, b) ≤ H(s, a − ρ)`, logo
  `|H(s, b)·f(·, b)| ≤ K·(|H(s, a − ρ)·f(·, a − ρ)| + |H(s, a + ρ)·f(·, a + ρ)|)`, integrável
  porque `s` está na classe. Pela convergência dominada (`continuousWithinAt_of_dominated`),
  `EU_s` é contínua na janela, em particular semicontínua superiormente.

**Reorganização.** `routeE_routeI_of_pay` dá as duas rotas a partir de "payoff limitado **ou**
razão limitada" (`hpay`). Os lemas `gap_farActions` … `gap_payTouchesCliff` agora recebem
`hpay`, `RouteE` e `RouteI` em vez do payoff limitado, e a mesma árvore de casos cobre o payoff
ilimitado com razão limitada. Isso não enfraquece a dívida em relação a R1: cada lema continua
carregando todas as hipóteses de R1, então é implicado por R1.

**Dívida restante**:

- `gap_payTouchesCliff` (seção 13), agora também para payoff ilimitado com razão limitada;
- `gap_noRouteWitness` (ver 14.1): nenhuma das três testemunhas. Payoff ilimitado, razões
  `f(·, b')/f(·, b)` ilimitadas para ações arbitrariamente perto de `a`, e utilidade ilimitada ou
  principal não integrável. É o regime dos "buracos" de semicontinuidade da etapa 2
  (massa que escapa para `x → ∞`). Um exemplo típico é uma família com cauda que se desloca com a
  ação. Ali `RouteE` pode falhar de fato, e a prova pediria escolher o tamanho da perturbação fora
  dos buracos.

> **Atualização (07:37 de 17/12, seção 17).** A testemunha `hpay` saiu de toda a cadeia, porque
> nenhum lema provado a usava; os `gap_*` recebem só `RouteE` e `RouteI`. A folha
> `gap_noRouteWitness` foi substituída por `gap_noRouteFacts` (`¬(RouteE ∧ RouteI)`). As menções a
> `hpay` e a `gap_noRouteWitness` nas seções 14–16 são históricas.

**Leitura econômica.** Razão de verossimilhança limitada entre ações próximas é uma hipótese
comum (vale, por exemplo, em famílias exponenciais com suporte comum e parâmetro numa vizinhança
compacta, quando a estatística suficiente é limitada, ou em misturas finitas com pesos positivos).
Ela diz que uma pequena mudança de esforço não cria do nada eventos que eram quase impossíveis.

### 14.1. Terceira testemunha: utilidade limitada [provado em Lean, 22:19]

A prova de `RouteE` na referência (`routeE_of_bounded`, via `aux_r1_moving_integral`, que usa o
lema de Scheffé) só usa o payoff limitado para limitar `|H(s(x), b)|` uniformemente em `b` perto
de `a`. Se a utilidade já é limitada, o payoff pode ser ilimitado:

- `UtilityBoundedNear s a`: `|H(s, b)| ≤ C` q.c. para `b ∈ [a − ρ, a + ρ]`;
- `PrincipalIntegrableNear s a`: `G(x − s)·f(·, b)` integrável para `b` perto de `a`, que é
  `RouteI` sem a hipótese degenerada;
- `lcu_routeE_of_utility` copia a prova da referência com essa cota.

`RouteEIWitness` reúne as três testemunhas (payoff limitado, razão limitada, utilidade limitada
com principal integrável). A árvore de casos recebe `hpay : RouteEIWitness`, e a dívida residual
passa a ser `gap_noRouteWitness` (nenhuma das três).

**Exemplo.** No modelo do penhasco, `clH w b = −exp(−w) − (exp(b(1 − w)) − 2)/b`, para `w ≥ 0`
e `b ∈ [a − ρ, a + ρ]` com `ρ = (a − 1)/2` vale `−1 − exp(a + ρ) ≤ H ≤ 2`
(`clModel_utilityBoundedNear`). Logo, nesse modelo, com um principal de utilidade integrável
(por exemplo neutro ao risco com resultado de média finita perto de `a`), o payoff ilimitado
**não** cria obstáculo: tudo recai em `gap_payTouchesCliff`.

**Leitura.** A cota que importa é sobre a utilidade do agente, e não sobre o resultado. CARA
(`−exp(−w)` em `[c, ∞)`) é limitada; utilidades ilimitadas acima (CRRA com `γ < 1`, log) é que
podem gerar os buracos de semicontinuidade, e só quando a razão de verossimilhança também é
ilimitada.

### 14.2. Quarta testemunha: cauda superior uniformemente integrável [provado em Lean, 00:56 de 17/12]

Para utilidades ilimitadas acima (log, CRRA com `γ < 1`) com payoff e razões de verossimilhança
ilimitados, `RouteE` continua valendo se:

- `UtilityLowerBoundedNear s a`: `L₀ ≤ H(s, b)` q.c. para `b ∈ [a − ρ, a + ρ]`. Isso vale, por
  exemplo, com `H(·, b)` crescente e `s ≥ c`, que já é a situação do modelo;
- `UtilityUpperTailUI s a`: para todo `ε > 0` existe `M₀` tal que
  `∫ (H(s, b) − M₀)⁺ f(·, b) ≤ ε` para todo `b ∈ A ∩ [a − ρ, a + ρ]`. Isso vale, por exemplo, se
  `E_b[|H(s, b)|^{1+δ}]` é limitado perto de `a` (Markov: a cauda é `≤ C / M₀^δ`).

**Prova (`lcu_routeE_of_tail`).** Escreva `H = min(H, M₀) + (H − M₀)⁺`. A truncada é limitada por
`|L₀| + |M₀|`, então sua esperança é contínua em `b` (a mesma `aux_r1_moving_integral`, por
Scheffé). A cauda é `≥ 0` em `b₀` e `≤ ε` perto de `b₀`. Logo
`EU(b) ≤ E_b[min(H, M₀)] + ε/3 < E_{b₀}[min(H, M₀)] + 2ε/3 ≤ EU(b₀) + 2ε/3`, que é a
semicontinuidade superior. Só se precisa do lado de cima: a cauda inferior poderia escapar sem
prejuízo, mas a cota inferior é usada para limitar a truncada.

**Efeito.** `RouteEIWitness` ganha um quarto disjunto: (cota inferior ∧ cauda UI ∧ principal
integrável perto de `a`). `gap_noRouteWitness` agora exige que a cauda superior da utilidade do
agente **não** seja uniformemente integrável perto de `a`, ou que o principal não seja
integrável, ou que a utilidade não tenha cota inferior. Essa é exatamente a situação em que
`EU_σ` pode ter um salto para baixo no limite (massa de utilidade alta escapando ao infinito), e
em que a semicontinuidade superior pode de fato falhar.

**Refinamento (01:08): a cota inferior é dispensável (`lcu_routeE_of_upperTail`).** A cota
inferior não decorre do modelo, porque `H(·, b)` é côncava mas não necessariamente crescente.
Ela também não é necessária. Trunque dos dois lados:

`H = max(min(H, M₀), −K) + (H − M₀)⁺ − (−K − H)⁺`, com `−K ≤ M₀`.

- A truncada é limitada por `|M₀| + K`, logo continua em `b` (Scheffé).
- A cauda superior é `≤ ε` uniformemente perto de `a`.
- A cauda inferior entra **com sinal negativo**. Em `b` basta que ela seja `≥ 0`. Em `b₀`, basta
  que seja pequena para `K = n` grande, o que a convergência dominada dá a partir da
  integrabilidade de `H(s, b₀) f(·, b₀)`, já parte de `IsSecondBest`.

Logo `RouteE` exige **apenas** a cauda superior UI. O quarto disjunto de `RouteEIWitness` passou
a ser `UtilityUpperTailUI ∧ PrincipalIntegrableNear`, sem `UtilityLowerBoundedNear`. O lema com
cota inferior (`lcu_routeE_of_tail`) fica como registro. Como `UtilityBoundedNear` implica a cauda
UI (com `M₀ = C` a cauda é zero), o terceiro disjunto é caso particular do quarto. Ele foi mantido
para não mexer em quem já o usa.

**O que sobra em `gap_noRouteWitness`:** payoff ilimitado, razões de verossimilhança ilimitadas
perto de `a`, e uma de duas coisas:

1. a cauda superior da utilidade do agente não é UI perto de `a`, que é o único mecanismo pelo
   qual `EU_s` pode saltar para baixo no limite;
2. o principal não é integrável perto de `a`.

A falha de `RouteE`, portanto, só pode vir de massa de utilidade alta escapando ao infinito.

### 14.3. Payoff uniformemente integrável [provado em Lean, 01:19 de 17/12]

A cauda UI da utilidade e a integrabilidade do principal decorrem de **uma** hipótese natural
sobre o resultado, que generaliza o payoff limitado da referência:

`PayoffUINear a`: para `b` perto de `a`, `x·f(·, b)` é integrável e
`∫ (|x| − N)⁺ f(·, b) ≤ ε` uniformemente para `N` grande. Isso vale, por exemplo, com `E_b[x²]`
limitado perto de `a`.

- **Principal** (`principalIntegrableNear_of_moment`; basta o primeiro momento). Na faixa
  `c < s < d + x` vale `x − s ∈ (−d, x − c)`. Por `G′ > 0` nesse intervalo e pela tangente,
  `G(−d) ≤ G(x − s)`. Pela tangente em 0, `G(x − s) ≤ G(0) + G′(0)(x − s)`. Logo
  `|G(x − s)| ≤ C₀ + C₁|x|`.
- **Agente** (`upperTailUI_of_payoffUI`). Por `MarginalDisutilityPos`, `H(w, ·)` é decrescente
  em todo intervalo dentro de `A` (`aux_H_antitoneOn`), e então `H(s, b) ≤ H(s, a − ρ)` na
  janela. Por concavidade em `w` (tangente em `c`) e pela faixa, `H(s, a − ρ) ≤ α + β|x|`, de
  modo que `(H − α − βN)⁺ ≤ β(|x| − N)⁺`.
- `routeEIWitness_of_payoffUI`: `PayoffUINear a → RouteEIWitness s a`, pelo quarto disjunto.

**Estado de `gap_noRouteWitness`.** Além das condições anteriores, o payoff **não** é
uniformemente integrável perto de `a`. Com payoff UI (qualquer segundo momento limitado), tudo
recai nos ramos com `RouteE` e `RouteI`, isto é, em `gap_farActions`. O resíduo é o caso em que a
massa de `x` escapa ao infinito quando `b → a` ou em que já falta o primeiro momento: situações
em que até a utilidade esperada do agente pode ser descontínua na ação.

> **Atualização (10:56 de 17/12, seção 19).** Payoff não UI **não** basta para cair numa folha
> aberta: o exemplo `esModel` tem payoff não UI e as duas rotas (pela terceira testemunha). Pelas
> cotas quadráticas, a utilidade do agente é integrável perto de `a` (seção 17). Sob
> `DiffUnderIntegralAt`, `RouteI` equivale a `PrincipalIntegrableNear` (seção 19.1).

## 15. Tentação integrada [provado em Lean, 22:39]

**Ideia.** `RouteF` limita `∂H/∂w (w, b)` **ponto a ponto**, em toda uma faixa de pagamentos.
A exclusão das ações distantes só precisa de uma cota para a variação da utilidade esperada da
ação alta `b` sob a perturbação `σ = s + τ`, com `|τ| ≤ K|t|C` no conjunto bom e `τ = 0` fora
dele. Pela concavidade de `H(·, b)` (`tangent_le`):

    H(s + τ, b) − H(s, b) ≤ τ·∂H/∂w (s, b) ≤ K|t|C·|∂H/∂w (s, b)|,

e portanto `EU_σ(b) − EU_s(b) ≤ K|t|C·E_b[|∂H/∂w (s, b)|·1{s ∈ [c + 1/K, d + K]}]`. Basta então
que essa **utilidade marginal integrada no contrato** seja limitada nas ações altas.

**Condição** (`IntegratedTemptationBounded`, em `H79R1Temptation.lean`): para todos `γ > 0`, `m`
e `ρ > 0`, existe `L` tal que, para toda ação `b ≥ a + ρ`, a função
`1{s ∈ [c + γ, m]}·|∂H/∂w (s, b)|·f(·, b)` é integrável, com integral `≤ L`.

**Provado** (sem `sorry`):

- `lci_delta_le`: a cota unilateral acima.
- `lci_far_excluded`: exclusão das ações distantes. A estrutura é a de `lc_far_excluded`, com a
  separação uniforme `hsep` acima de `a` e `far_below` da referência abaixo de `a`.
- `lci_dominates`: R1 com `RouteE`, `RouteI` e `IntegratedTemptationBounded`, sem payoff limitado
  e sem `RouteF`.
- `gap_payTouchesCliff` passa a ser provado por casos, e a dívida fica em
  **`gap_temptationUnbounded`**: além de tudo o que já se assumia, a tentação integrada é
  ilimitada.

**No modelo do penhasco.** `∂H/∂w = exp(−w) + exp(b(1 − w))`. Nos estados pagos no penhasco ou
acima dele (`s ≥ 1`), a derivada é `≤ 2`, qualquer que seja a massa. A tentação integrada só
explode por estados pagos **estritamente abaixo** do penhasco, cuja massa sob `b` some mais
devagar que `exp(−b(1 − s))`. Junto com `¬BelowCliffMass`, que impede a massa abaixo do penhasco
de punir as ações altas, sobra uma faixa fina, que difere só por fatores subexponenciais:

- `¬BelowCliffMass`: grosso modo, a massa no nível `1 − ε'` é `O(b·exp(−b(ε' − ε)))` para todo
  `ε > 0`;
- `¬IntegratedTemptationBounded`: a massa no nível `1 − ε'` **não** é `O(exp(−bε'))`.

Exemplo do resíduo: um estado pago `1 − ε'` com massa `b·exp(−bε')` sob a ação `b`. A utilidade
desse estado contribui com `≈ −1` (não pune), a tentação marginal com `≈ b` (explode). Só que o
ganho **efetivo** de subir o pagamento desse estado em `τ` é
`≈ (1 − exp(−bτ))·exp(bε')/b·b·exp(−bε') = 1 − exp(−bτ)`: limitado, mas **não** vai a `0` de
modo uniforme em `b`. Então, para todo `t > 0`, alguma ação muito alta ganha `≈ 1` com a
perturbação que sobe esse estado. Se a folga `EU_s(a) − EU_s(b)` dessas ações for menor que `1`,
a perturbação local que sobe esse pagamento **falha** de verdade. Esse é o primeiro mecanismo
concreto em que a abordagem local quebra, e não só a técnica de prova.

**O que isso ainda não é.** Não é contraexemplo a R1:

1. a tricotomia pode escolher `η ≤ 0` nesse estado (baixar o pagamento perto do penhasco só
   piora as ações altas). Esse é o caminho do cone da seção 11.3;
2. R1 pede algum contrato dominante, não necessariamente perto de `s`.

**Próximo passo sugerido.** A cota da tentação pode ser **unilateral**. Se a perturbação só
**baixa** o pagamento nos estados abaixo do penhasco (`τ ≤ 0` ali), esses estados não tentam
nenhuma ação alta, porque `H(·, b)` é crescente (`∂H/∂w > 0` no modelo). Isso pede a tricotomia
em cone, com direções de sinal restrito, que ainda não existe em Lean.

## 16. Tricotomia em cone [22:56; parte abstrata em Lean]

**Por que é de dimensão finita.** As direções admissíveis formam o cone
`K = {η teste : η ≤ 0 q.c. em Z}`, com `Z` os estados pagos logo abaixo do penhasco. Os três
funcionais da tricotomia, `ℓ₁ η = ∫η f_a` (utilidade do agente em `a`), `ℓ₂ η = ∫η (f_a' + κ f_a)`
(condição de primeira ordem) e `ℓ₃ η = ∫ mrs·η f_a` (custo do principal), levam `K` num cone convexo
de `ℝ³`. Basta separar em dimensão finita (Hahn–Banach em `ℝ²`), sem dualidade `L¹/L^∞`, que era o
"trabalho grande" previsto na seção 11.3.

**Alternativa** (`cone_alternative`, em `H79R1Cone.lean`). Suponha que o espaço de linearidade de
`K` (direções nulas em `Z`) contenha `η₀` com `ℓ₂ η₀ = 1`. Então vale um dos dois:

- **(A) direção de melhora:** existe `η ∈ K` com `ℓ₁ η > 0`, `ℓ₂ η = 0`, `ℓ₃ η < 0`;
- **(F) certificado de Farkas:** existem `ψ₁ ≤ 0 ≤ ψ₃`, não ambos nulos, e `ψ₂` com
  `ψ₁ℓ₁ + ψ₂ℓ₂ + ψ₃ℓ₃ ≥ 0` em todo `K`.

Prova: `C = {(ℓ₁ η, ℓ₃ η) : η ∈ K, ℓ₂ η = 0}` é um cone convexo de `ℝ²`, disjunto do quadrante
aberto `{u > 0, v < 0}` se (A) falha. Hahn–Banach separa os dois; como ambos são cones, o
separador `(ψ₁, ψ₃)` fica `≥ 0` em `C` e `< 0` no quadrante, o que dá os sinais. Para incluir
`ℓ₂`, aplica-se o separador a `η − ℓ₂(η)·η₀ ∈ K`, e `ψ₂ = −(ψ₁ℓ₁η₀ + ψ₃ℓ₃η₀)`.

**Leitura de (F) no modelo.** Com `g = ψ₁ f_a + ψ₂ (f_a' + κ f_a) + ψ₃ mrs·f_a`, testar (F) com
`±1_A` fora de `Z` e com `−1_A` dentro de `Z` dá `g = 0` q.c. fora de `Z` e `g ≤ 0` q.c. em `Z`. Se
`ψ₂ ≠ 0`:

- fora de `Z`, a razão de verossimilhança `f_a'/f_a` é função só de `x`, ou seja, (16) vale e o
  sinal `y` não informa;
- em `Z`, ela fica **de um lado** de uma função de `x`, ou seja, (16) vale "pela metade".

Esse é o caso (b′) da seção 11.3. Se `ψ₂ = 0`, então `mrs` é constante fora de `Z` (e limitada
de um lado em `Z`), o que leva ao caso C da referência.

**Por que (F) é raro com sinal informativo em `Z`.** Pela condição de primeira ordem de `s`, as
direções que só dependem de `x` levam a imagem para um plano `P = {φ = 0}`, com
`φ = ℓ₃ − λℓ₁ − μℓ₂` (multiplicadores de Holmström). Num estado `p` de uma fibra informativa em
`Z`, a direção `−1_{p}` tem `φ = μ·f·(ℓ(p) − h(x))`, onde `ℓ = f_a'/f_a` e `h(x)` é a média de `ℓ`
na fibra. Se `μ ≠ 0`, sempre há estados dos dois lados de `h(x)`, e a imagem do cone contém um
semiespaço aberto `{φ < 0}`, que corta o alvo (A). Logo, **com `μ ≠ 0` e `y` informativo em
`Z`, vale (A)**. Isso não é cópia da referência; é a parte nova que falta formalizar.

**Plano em Lean** (próximas etapas):

1. `cone_alternative` [feito, abstrato];
2. instanciar `K` com os testes da referência (`auxGenTest`) e `η ≤ 0` em `Z`, e traduzir (F)
   em afirmações q.c. sobre `g` [feito, 23:37: `aux_cone_trichotomy`];
3. exclusão das ações distantes para `η ≤ 0` em `Z`: a cota de tentação só precisa de
   `E_b[|∂H/∂w|]` fora de `Z` e da parte negativa de `∂H/∂w` em `Z` [feito, 23:52: `lcz_*`];
4. ligar a `lc_dominates_caseA` da referência e reduzir `gap_temptationUnbounded` ao certificado
   (F).

### 16.1. Versão em teoria da medida [provado em Lean, 23:37]

`aux_cone_trichotomy` (em `H79R1Cone.lean`) tem as mesmas hipóteses de `aux_r1_trichotomy` da
referência (conjuntos bons `E n` crescentes que cobrem quase tudo, pesos `w₁, w₂, w₃` integráveis
em cada `E n`), mais um conjunto mensurável `Z` e uma função-teste `η₀` nula em `Z` com
`∫ η₀ w₂ = 1`. A conclusão é uma de duas:

- **(A)** existe função-teste `η` com `η ≤ 0` q.c. em `Z`, `∫ η w₁ > 0`, `∫ η w₂ = 0` e
  `∫ η w₃ < 0`;
- **(F)** existem `ψ₁ ≤ 0 ≤ ψ₃`, não ambos nulos, e `ψ₂` tais que `g = ψ₁w₁ + ψ₂w₂ + ψ₃w₃` é
  `= 0` q.c. fora de `Z` e `≤ 0` q.c. em `Z`.

A tradução de (F) testa o certificado com `±1_{Zᶜ}·η` (que estão no cone) para obter `g = 0` fora
de `Z`. Em `Z`, usa `−1_{B ∩ E n ∩ Z}` e `ae_nonneg_of_forall_setIntegral_nonneg`. O lema auxiliar
`aux_cone_indicator_mem` mostra que cortar uma função-teste num conjunto mensurável dá outra
função-teste.

Com `w₁ = f_a`, `w₂ = f_a' + κ f_a` e `w₃ = mrs·f_a`, o caso (F) com `ψ₂ ≠ 0` é exatamente a
versão unilateral de (16) da seção 11.3 (b′).

### 16.2. Ações distantes com `η ≤ 0` em `Z` [provado em Lean, 23:52]

**Exclusão unilateral.** As provas de dominação da referência (casos A e C) só perturbam com
`t > 0`. A definição `lcFarExcl` pedia a exclusão das ações distantes para `|t| ≤ t₁`. A nova
`lcFarExclPos` pede só `0 ≤ t ≤ t₁`. `lc_best_response`, `lc_dominates_caseA'` e
`lc_dominates_caseC'` (em `H79R1Cliff.lean`) passaram a usá-la. Os nomes antigos
`lc_dominates_caseA/C` continuam aceitando a versão bilateral, via `lcFarExcl.toPos`, e todos os
lemas anteriores compilam sem mudança.

**Sinal da perturbação** (`lcz_sigma_le`). Com `t ≥ 0` e `η ≤ 0` em `Z`, o contrato perturbado `σ`
satisfaz `H(σ, a) = H(s, a) + tη ≤ H(s, a)`. Como `H(·, a)` é estritamente crescente no conjunto
`J` da referência, onde estão `s` e `σ`, vale `σ ≤ s` em `Z`.

**Tentação em cone** (`coneWeight`, `ConeTemptationBounded`, `lcz_delta_le`). Pela tangente da
função côncava, `H(σ, b) − H(s, b) ≤ (σ − s)·∂H/∂w (s, b)`. Em `Z`, com `σ ≤ s`, isso é no máximo
`|σ − s|·max(−∂H/∂w, 0)`: só uma utilidade marginal **negativa** tenta. Fora de `Z`, vale
`|σ − s|·|∂H/∂w|`. `ConeTemptationBounded` limita a integral desse peso nas ações altas.

**Dominação** (`lcz_far_excluded`, `lcz_dominates_caseA`). Uma direção do caso A com `η ≤ 0` em
`Z` (o que `aux_cone_trichotomy` produz) mais `ConeTemptationBounded` dão R1.

**No modelo do penhasco.** `∂H/∂w > 0` em toda parte, então o peso em `Z` é zero. Se `Z` contém
os estados pagos abaixo do penhasco, `ConeTemptationBounded` só olha os estados no penhasco ou
acima dele, onde `∂H/∂w ≤ 2`: a condição vale com qualquer massa. **O exemplo da seção 15 deixa de
ser obstáculo para direções do cone.**

**O que falta** para reduzir `gap_temptationUnbounded`:

- produzir `η₀` nula em `Z` com `ℓ₂ η₀ = 1` (sinal informativo fora de `Z`, ou variação em `x`
  fora de `Z`);
- tratar o certificado (F), que é a versão unilateral de (16), e o caso C da referência.

### 16.3. A direção `η₀` e o resíduo do certificado [provado em Lean, 00:04 de 17/12]

**`η₀`** (`lcz_coneDirection`). Seja `w₂ = f_a' + κ f_a` o peso da condição de primeira ordem. Se
`w₂` não é nulo q.c. fora de `Z`, o lema da referência `aux_gen_ae_eq_zero_of_ell` (aplicado a
`1_{Zᶜ} w₂`) dá uma função-teste `η₁` com `∫ η₁ 1_{Zᶜ} w₂ ≠ 0`. Então
`η₀ = (∫ η₁ 1_{Zᶜ} w₂)⁻¹ · 1_{Zᶜ} η₁` é nula em `Z`, está nas funções-teste (`aux_cone_indicator_mem`)
e tem `ℓ₂ η₀ = 1`. Com isso, `aux_cone_trichotomy` dá:

- o caso A com `η ≤ 0` em `Z`, que é fechado por `lcz_dominates_caseA`;
- ou o certificado `ConeCertificate s a Z`.

**Corte em Lean.**

- `ConeDirectionAvailable s a`: existe `Z` mensurável com `ConeTemptationBounded`, com `w₂ ≢ 0`
  fora de `Z`, e sem certificado. Nesse caso R1 vale (`lcz_dominates`, sem `sorry`).
- `gap_temptationUnbounded` agora é provado por casos. A dívida passou para
  **`gap_noConeDirection`**, que tem todas as hipóteses anteriores mais
  `¬ ConeDirectionAvailable`.

**O que o certificado diz** (formalizado em 00:14 de 17/12; ver seção 16.4). Fora de `Z`, dividindo por `f > 0`:

`ψ₁ + ψ₂·(f_a/f + κ(x)) + ψ₃·mrs(x) = 0`.

Como `κ` e `mrs` dependem só de `x`:

- **`ψ₂ ≠ 0`**: em `Zᶜ`, `f_a/f` é função de `x` apenas, isto é, `y` não é informativo fora de `Z`
  (a condição (16) do artigo restrita a `Zᶜ`).
- **`ψ₂ = 0`**: `ψ₁ + ψ₃·mrs = 0` em `Zᶜ`. Com `ψ₁ ≤ 0 ≤ ψ₃` não ambos nulos e `mrs > 0`, isso
  força `ψ₃ > 0` e `mrs ≡ −ψ₁/ψ₃` em `Zᶜ`: partilha de risco de primeiro ótimo fora de `Z` (o
  análogo do caso C da referência). Em `Z` vale ainda `ψ₁ + ψ₃·mrs ≤ 0`, isto é, `mrs ≤ −ψ₁/ψ₃`.

**Leitura do resíduo.** `gap_noConeDirection` só pode ocorrer se, para todo `Z` com tentação em
cone limitada e `w₂ ≢ 0` fora de `Z`, vale uma de duas: `y` não é informativo em `Zᶜ`, ou a
partilha é de primeiro ótimo em `Zᶜ`. Como `y` é informativo no todo, todo conjunto `Z` que deixa
fora a parte informativa precisa ter tentação ilimitada. Ou seja, a parte informativa precisa
estar justamente nos estados de tentação alta, onde `∂H/∂w (s, b)` é grande e positiva para as
ações altas. No modelo do penhasco, `∂H/∂w ≤ 2` acima do penhasco, e `Z` = estados abaixo do
penhasco tem tentação em cone limitada. O resíduo então exige que `y` só seja informativo nos
estados pagos abaixo do penhasco, ou que a partilha seja de primeiro ótimo nos demais.

**Próximos passos possíveis:**

1. formalizar a leitura acima [feito, seção 16.4];
2. versão do caso C da referência para `Z` (`mrs` constante em `Zᶜ`, `mrs ≤ const` em `Z`);
3. testar a leitura no modelo do penhasco com `y` informativo só abaixo do penhasco: se a
   tentação explode ali, é um candidato a contraexemplo do caminho local, não necessariamente de
   R1.

### 16.4. Leitura formal do certificado [provado em Lean, 00:14 de 17/12]

`coneCertificate_cases` (em `H79R1ConeFar.lean`, sem `sorry`). Suponha que `w₂ ≢ 0` fora de `Z`.
Então um certificado de Farkas em `Z` implica uma de duas:

- **(escore)** existe `φ : ℝ → ℝ` com `f_a(x, y, a) = φ(x)·f(x, y, a)` q.c. em `Zᶜ` (caso
  `ψ₂ ≠ 0`, pura álgebra);
- **(primeiro ótimo)** existe `α > 0` com `mrs ≡ α` q.c. em `Zᶜ` e `mrs ≤ α` q.c. em `Z` (caso
  `ψ₂ = 0`).

Pontos da prova:

- `w₂ ≢ 0` fora de `Z` garante que `Zᶜ` não é nulo. Sem isso, o certificado `ψ₁ < 0`, `ψ₃ = 0`
  valeria de forma vazia.
- `ψ₃ > 0` no caso `ψ₂ = 0`: se `ψ₃ = 0`, então `ψ₁ ≠ 0` e `ψ₁ f = 0` em `Zᶜ` com `f > 0`, o que
  força `Zᶜ` nulo.
- `α > 0` usa `lcz_mrs_pos`: `mrs = G'(x − s)/H_w(s, a) > 0` q.c., por `hG`, `hband` e `hH1`.

`noConeDirection_cases`: sob `¬ ConeDirectionAvailable` (a hipótese de `gap_noConeDirection`),
todo `Z` mensurável com tentação em cone limitada e `w₂ ≢ 0` fora de `Z` cai num dos dois casos.

**Ressalva sobre "informativo" — corrigida às 01:39 de 17/12 (ver seção 16.10).** A versão
anterior desta ressalva dizia que o caso (escore), por ser local, não contradiz `hinf`, e que
fechá-lo exigiria uma hipótese local de informatividade. **Isso estava errado.** A ponte do local
para o global já existe na referência:

- `aux_r1_not_eq16At` (`NonseparableSignalModel.lean`) usa a classe da nota de rodapé 21
  (`h21`: a equação (16) vale em toda ação de `A` ou em nenhuma) e `hinf` para dar
  `¬ Eq16At a`;
- no setup, `AuxR1Setup.no16 : ¬ Eq16At a`, isto é, o escore em `a` **não** é q.c. uma função só
  de `x` no espaço inteiro. `Eq16At` não exige mensurabilidade da função de `x`.

Logo não falta hipótese local. O que falta é passar de "escore função de `x` em `Zᶜ`, para cada
`Z`" a "escore função de `x` em quase todo o espaço". A seção 16.10 faz isso sob uma cobertura
enumerável.

### 16.5. Caso C fora de `Z` [provado em Lean, 00:28 de 17/12]

**Onde a referência usa `mrs` constante.** Em `dominates_caseC`, a hipótese global `mrs ≡ α`
aparece duas vezes:

1. em `R_pos`, para obter `α > 0` e `R = ∫ G(x − s)·f_a > 0`, pela regra de Borch;
2. em `∫ mrs·η·f_{a'} = α·∫ η·f_{a'}`, onde basta `mrs = α` no suporte de `η`.

**`lcz_dominates_caseC`.** Cópia de `lc_dominates_caseC'` com três hipóteses no lugar de `mrs ≡ α`
global: `α > 0`, `R > 0` e `mrs = α` onde `η ≠ 0`. A prova é a mesma; só muda o passo de `hmrs`.

**A direção** (`aux_cone_offZ_direction`, lema geral de teoria da medida). Se `w₁` e `w₂` são
linearmente independentes em `Zᶜ`, existe uma função-teste nula em `Z` com `∫ η w₁ = 0` e
`∫ η w₂ = 1`.

- Prova: tome `L = (ℓ₁, ℓ₂)` com pesos `1_{Zᶜ} w_i`. Se `L` não é sobrejetora, existe um
  funcional `g ≠ 0` que anula a imagem (`Submodule.exists_le_ker_of_lt_top`). Escrevendo
  `g(x, y) = u x + v y`, vale `∫ η·1_{Zᶜ}(u w₁ + v w₂) = 0` para toda função-teste. O lema da
  referência dá `u w₁ + v w₂ = 0` q.c. em `Zᶜ`, e a independência força `u = v = 0`, ou seja,
  `g = 0`, absurdo. Corta-se então a pré-imagem de `(0, 1)` a `Zᶜ`.
- No modelo (`lcz_offZ_direction`), com `w₁ = f` e `w₂ = f_a + κ f`: uma combinação nula em `Zᶜ`
  com `v ≠ 0` dá `f_a = −(u/v + κ(x))·f`, que é o caso do escore. Com `v = 0`, dá `u f = 0`, e
  `f > 0` força `u = 0`. Assim, **"escore em `a` não é função de `x` em `Zᶜ`"** basta para ter a
  direção. Essa hipótese também garante que `Zᶜ` não é nulo.

**Montagem** (`ConeFirstBestAvailable`, `lcz_dominates_firstBest`). As hipóteses são:

- `R > 0`;
- um `Z` mensurável com tentação em cone limitada;
- escore em `a` que não é função de `x` em `Zᶜ`;
- `mrs ≡ α > 0` em `Zᶜ`.

Com isso, R1 vale. A direção é nula em `Z`, portanto `≤ 0` em `Z`, e `lcz_far_excluded` exclui as
ações distantes.

**Novo corte.** `gap_noConeDirection` agora é provado por casos, e a dívida passou para
**`gap_noConeFirstBest`**. `noCone_score` descreve esse resíduo: se `R > 0`, então em **todo** `Z`
mensurável com tentação em cone limitada, o escore em `a` é função de `x` em `Zᶜ`.

**Leitura do resíduo.** `gap_noConeFirstBest` só pode acontecer em um de dois casos:

- **(a)** `R ≤ 0`: o principal não ganharia, em primeira ordem, com uma ação mais alta. A
  referência só obtém `R > 0` sob `mrs` constante global (Borch). No caso geral, `R > 0` é o sinal
  do multiplicador `μ > 0` da condição de primeira ordem do problema só com `x`, que é a
  Proposição 1 de Holmström. Não está disponível aqui.
- **(b)** `R > 0` e a parte de `y` que informa sobre `a` (o escore) vive só onde a tentação em cone
  é ilimitada: todo `Z` com tentação limitada deixa fora dele um escore que só depende de `x`.

**Próximos passos possíveis:**

1. Tomar `Z = ∅` e `Z = ` todo o espaço em `noCone_score`, e ver o que sai. Com `Z = ∅`, a
   tentação em cone é a integrada, que é ilimitada no resíduo, então não dá nada. Com `Z` = todo o
   espaço, `Zᶜ` é vazio, então também não dá nada. O ganho tem que vir de `Z` intermediários: por
   exemplo, `Z` = estados onde `∂H/∂w (s, b) ≥ 0` para todas as ações altas.
2. Tratar o caso `R ≤ 0` [`R < 0` feito, seção 16.6]: com `R < 0`, a direção espelhada (agente
   descendo) daria R1, se as ações abaixo de `a` forem controláveis. Isso pede versões espelhadas de `caseC_bump` e
   `caseC_loc`. `R = 0` parece genuinamente de segunda ordem.

### 16.6. Caso C espelhado, `R < 0` [provado em Lean, 00:38 de 17/12]

**`lcz_dominates_caseC_neg`.** É a mesma prova de `lcz_dominates_caseC`, com três trocas:

- a direção tem `∫ η (f_a + κ f) = −1`;
- o ponto de teste é `a − h`, e a localização usa `e = a − a'`;
- a taxa do principal usa `c = −R/2`.

Todos os ingredientes são simétricos em `b − a`: `near_expansion`, crescimento quadrático
superior e inferior, `aux_r1_caseC_bump` e `aux_r1_caseC_loc`. O agente desce para `a' < a`, e o
principal ganha `(−R)·(a − a')/2 − O(t²) > 0`.

As ações abaixo de `a` não pedem nada novo. A direção `−η` também é nula em `Z`, então continua no
cone. A exclusão unilateral (`lcz_far_excluded`, só `t ≥ 0`) já cobre as ações distantes dos dois
lados, porque `far_below` trata `b < a`.

**Generalização.** `ConeFirstBestAvailable` agora pede `R ≠ 0` em vez de `R > 0`.
`lcz_dominates_firstBest` faz `rcases` no sinal: com `R > 0` usa `η`, com `R < 0` usa `−η`.

**Resíduo atual** (`gap_noConeFirstBest`). Só pode ocorrer em um de dois casos:

- **(a)** `R = 0` exatamente: o principal é indiferente, em primeira ordem, a mover a ação. Mover a
  ação com partilha de primeiro ótimo em `Zᶜ` não dá ganho de primeira ordem.
- **(b)** `R ≠ 0`, e em todo `Z` com tentação em cone limitada o escore em `a` só depende de `x`
  em `Zᶜ` (`noCone_score`).

### 16.7. Os conjuntos de tentação limitada formam um filtro [provado em Lean, 00:45 de 17/12]

Seja `𝓕` a família dos `Z` mensuráveis com `ConeTemptationBounded s a Z`
(`H79R1ConeFilter.lean`, sem `sorry`):

- **Fechada para cima** (`coneTemptationBounded_mono`). Se `Z ⊆ Z'`, o peso de `Z'` é menor, pois
  `max(−H_w, 0) ≤ |H_w|` (`coneWeight_anti`).
- **Fechada para interseções finitas** (`coneTemptationBounded_inter`). Vale
  `w_{Z₁∩Z₂} ≤ w_{Z₁} + w_{Z₂}` (`coneWeight_inter_le`), e as cotas somam.
- **`∅ ∈ 𝓕` se e só se `IntegratedTemptationBounded`** (`coneTemptationBounded_empty_iff`).

No resíduo, `IntegratedTemptationBounded` falha, então `𝓕` é um **filtro próprio**.

**Resíduo reescrito** (`noCone_score_inter`). Com `R ≠ 0`, `noCone_score` vale em `Z₁ ∩ Z₂`.
Então o escore em `a` só depende de `x` em `Z₁ᶜ ∪ Z₂ᶜ`, com **uma única** `φ`, e o mesmo vale para
uniões finitas. O sinal `y` só pode ser informativo em `a` dentro do "núcleo" do filtro: o
conjunto dos estados que todo `Z ∈ 𝓕` contém. Pela seção 15, nesses estados a tentação
integrada das ações altas explode.

**Ressalva (revista às 01:39 de 17/12).** O filtro não é necessariamente fechado para
interseções enumeráveis (as cotas `L` podem crescer), então o "núcleo" não é, em geral, um
elemento de `𝓕`. Isso **não** é o obstáculo: a seção 16.10 mostra que basta uma sequência em `𝓕`
de interseção nula, sem que essa interseção esteja em `𝓕`. O "argumento global" que esta ressalva
pedia é `AuxR1Setup.no16` (seção 16.4, ressalva corrigida).

### 16.8. O subcaso `R = 0` e a Proposição 1 [análise, 01:20 de 17/12; hipótese]

**Atualização (07:19 de 17/12).** Sob `ConeFilterCovers`, o subcaso `R = 0` está fechado
(seção 16.15): a cobertura cola o primeiro ótimo em Borch global, e `R_pos` se aplica. O que
segue continua valendo para `R = 0` **sem** cobertura.

Na referência, `R_pos` (`NonseparableDomination.lean`) obtém `R = ∫ G(x − s) f_a > 0` sob Borch
global (`mrs ≡ α`). É o argumento da Proposição 1 de Holmström (`μ > 0`):

- `borch` dá um conjunto `S` de medida cheia onde `x ↦ x − s(x)` é estritamente crescente e
  `s` é crescente. Então `ψ₂ = G(x − s) − G(−d)` é monótona, e `ψ₁ = H(s, a) − H(c, a)` é
  comonótona com `ψ₂`.
- `aux_gen_fosd_kernel_strict`, com `F_a ≤ 0` e a condição de primeira ordem do agente
  (`aux_r1_ic_pos`: `∫ ψ₁ f_a > 0`), dá `∫ ψ₂ f_a > 0`.

**Por que não se estende ao resíduo do cone.** Em `gap_noConeFirstBest` só se sabe que
`mrs = α` fora de `Z` e `mrs ≤ α` em `Z`. Para `x < y` com `x ∈ Z` e `y ∉ Z`, de
`G′(x − s(x)) ≤ α H_w(s(x)) ` e `G′(y − s(y)) = α H_w(s(y))` não se tira a ordem entre
`x − s(x)` e `y − s(y)`. A desigualdade tem o sentido errado para o argumento de contradição de
`borch`. Logo a monotonicidade de `ψ₂` em `S` pode falhar, e o núcleo FOSD não se aplica.

**Leitura econômica.** `R = 0` com partilha de primeiro ótimo fora de `Z` é o análogo local de
"`μ = 0`". A Proposição 1 o exclui quando a partilha é de primeiro ótimo **em toda parte**. No
resíduo, `Z` é o núcleo de tentação (seção 16.7), onde o agente recebe **mais** que na partilha
de primeiro ótimo (`mrs < α` significa salário relativamente alto para o agente). Excluir
`R = 0` exige então controlar a contribuição de `Z` em `∫ G(x − s) f_a`. Uma hipótese
suficiente, a sinalizar como proposta alternativa, seria `F_a ≤ 0` restrito a `Zᶜ` com `Z` de
medida desprezível sob `f_a`. Ela não foi formalizada.

### 16.9. Corolário: com payoff UI resta só o cone [provado em Lean, 01:24 de 17/12]

`valuable_of_informative_of_payoffUI` tem as hipóteses e a conclusão de `valuable_of_informative`
**mais** `PayoffUINear a`. Isso é uma proposta alternativa: não altera o enunciado original. A
prova não chama `gap_noRouteWitness`. O `sorryAx` dela vem só de `gap_noConeFirstBest`, através
de `gap_farActions`.

Para modelos com resultado de segundo momento limitado perto de `a`, portanto, R1 se reduz
inteiramente ao resíduo do cone: `R = 0` (seção 16.8) ou escore localmente não informativo fora
de todo `Z` com tentação em cone limitada (seção 16.7).

> **Atualização (10:56 de 17/12).** A folha do cone é hoje `gap_noConeCover` (seções 16.11 e
> 16.15), e `gap_noRouteWitness` virou `gap_noRouteFacts` (seção 17). Desde 07:57 o corolário é
> provado como caso de `valuable_of_informative_of_routeFacts` (seção 18). Que ele não depende de
> `gap_noRouteFacts` está checado mecanicamente (seção 19.4).

### 16.10. Colagem: cobertura enumerável fecha o ramo do escore [provado em Lean, 01:39 de 17/12]

Arquivo `HolmstromProofs/H79R1ConeCover.lean`, sem `sorry`. O subcaso `R = 0` segue congelado
(seção 16.8). Aqui `R ≠ 0`.

**Definição.** `ConeFilterCovers s a`: existe uma sequência `Z_n` de conjuntos mensuráveis com
tentação em cone limitada e `ν(⋂ Z_n) = 0`. Equivalente: os complementos `Z_nᶜ`, onde o cone não
restringe a perturbação, cobrem quase todo o espaço. A interseção não precisa estar em `𝓕`.

**Prova (`eq16At_of_coneFilterCovers`).**

1. Troque `Z_n` pelas interseções parciais `W_n = Z_0 ∩ ⋯ ∩ Z_n` (`coneAccInter`). Elas seguem
   mensuráveis e em `𝓕` (`coneAccInter_mem`, por `coneTemptationBounded_inter`), decrescem e
   `ν(⋂ W_n) = 0`.
2. `noCone_score` dá, para cada `n`, uma `φ_n` com `f_a = φ_n(x)·f` q.c. fora de `W_n`. Por
   `ae_all_iff`, isso vale para todo `n` simultaneamente, q.c.
3. Q.c. o ponto está fora de algum `W_{n₀}`, logo fora de todo `W_m` com `m ≥ n₀`. Como
   `f > 0` q.c. em `a`, vale `φ_m(x) = f_a/f` para todo `m ≥ n₀`: a sequência é eventualmente
   constante.
4. `ψ(x) = limUnder (φ_m(x))` satisfaz `f_a/f = ψ(x)` q.c., ou seja, `Eq16At a`.

`false_of_coneFilterCovers`: com `AuxR1Setup.no16`, isso é uma contradição. **Logo, no resíduo de
`gap_noConeFirstBest` com `R ≠ 0`, o filtro não cobre o espaço.**

**O que sobra do ramo do escore.** Uma obstrução só de tentação, sem escore: não existe sequência
em `𝓕` de interseção nula. Equivalentemente, a união essencial dos conjuntos "mansos" (os
complementos dos elementos de `𝓕`) deixa de fora um conjunto `B` de medida positiva. Para isso é
preciso que todo subconjunto de medida positiva de `B` tenha tentação ilimitada; exemplo: tentação
explodindo uniformemente em `b` num conjunto de medida positiva.

**Condição suficiente para a cobertura (hipótese, não formalizada).** Se
`sup_{b > a} |H_w(s(x), b)|·f(·, b)/f(·, a) < ∞` q.c. e `∫ max(−H_w(s, b), 0) f_b` é limitada nas
ações altas (automático com `H_w ≥ 0`), os conjuntos `{sup ≤ K}`, `K ∈ ℕ`, são complementos de
elementos de `𝓕` e cobrem o espaço. A mensurabilidade desses conjuntos pede supremo sobre o denso
enumerável `D` do setup e continuidade de `H_w` em `b`, que o setup não dá. Exemplo: família normal
de locação com o penhasco, onde a razão de verossimilhança cai como `exp(−b²/2)`.

**Ressalva técnica.** Se `max(−H_w, 0)` não tiver integral limitada nas ações altas, `𝓕` pode ser
vazio. Aí o resíduo do escore é vazio e o cone não dá informação nenhuma.

### 16.11. Divisão formal de `gap_noConeFirstBest` [provado em Lean, 01:47 de 17/12]

`gap_noConeFirstBest` não tem mais `sorry` próprio. É provado por casos, em `H79R1.lean`:

1. `R = 0` → `gap_coneRZero` (**dívida aberta, congelada**; seção 16.8).
2. `R ≠ 0` e `ConeFilterCovers s a` → contradição, por `false_of_coneFilterCovers` (seção 16.10).
   O setup `AuxR1Setup` é montado ali mesmo, com o denso enumerável de `A`.
3. `R ≠ 0` e `¬ ConeFilterCovers s a` → `gap_noConeCover` (**dívida aberta**).

As folhas com `sorry` de toda a árvore de R1 são agora três: `gap_coneRZero`, `gap_noConeCover` e
`gap_noRouteWitness`. A primeira é o análogo local de `μ = 0`. A segunda é uma condição só sobre a
tentação das ações altas, sem escore. A terceira só existe se o payoff não for UI perto de `a`.

**Atualização (07:19 de 17/12).** `gap_coneRZero` foi removida (seção 16.15). Com cobertura,
`R = 0` fecha; sem cobertura, ele passou para `gap_noConeCover`, que não pede mais `R ≠ 0`.
Sobram duas folhas. (Às 07:37, `gap_noRouteWitness` se dividiu em duas, seção 17: são três
folhas desde então.)

### 16.12. Cobertura a partir da condição suficiente [provado em Lean, 01:56 de 17/12]

Arquivo `HolmstromProofs/H79R1ConeCover.lean`, sem `sorry`.

**Forma da condição.** O supremo `sup_{b > a} |H_w(s, b)|·f_b/f_a` pode não ser mensurável, e
o setup não dá continuidade de `H_w` em `b` para reduzi-lo ao denso enumerável. Por isso a
condição é enunciada com um **majorante mensurável**:

`TemptationRatioMajorized s a`: existe `K` mensurável tal que, para cada `b ∈ A` com `b > a`,
`|H_w(s(x), b)|·f(·, b) ≤ K·f(·, a)` q.c.

Quando o supremo é mensurável e finito q.c., ele próprio serve de `K`. O conjunto nulo pode
depender de `b`.

**Lemas.**

- `coneTemptationBounded_univ_of_mono`: se `H_w(·, b) ≥ 0` para todo `b > a` em `A`, o espaço
  inteiro tem tentação em cone limitada (o peso `max(−H_w, 0)` é zero). É a condição que impede o
  filtro de ser vazio (seção 16.10, ressalva técnica).
- `coneTemptationBounded_of_majorant`: se `univ ∈ 𝓕`, então `{n < K} ∈ 𝓕` para todo `n ≥ 0`.
  Em `{K ≤ n}` o peso `|H_w|·f_b` é no máximo `n·f_a`, que integra a `n`. Fora dele o peso é o
  de `univ`. A cota é `L_univ + n`.
- `coneFilterCovers_of_majorant`: `Z_n = {n < K}`, `n ∈ ℕ`. A interseção é **vazia** (todo real
  é menor que algum natural), não só nula.
- `false_of_majorant`: no resíduo com `R ≠ 0`, `H_w ≥ 0` nas ações altas e o majorante dão uma
  contradição (via `false_of_coneFilterCovers`).

**Consequência para `gap_noConeCover`.** Lá se tem `¬ ConeFilterCovers`, logo falha
`H_w ≥ 0` nas ações altas ou falha o majorante mensurável. Com utilidade crescente no salário (o
caso econômico usual, que vale no modelo do penhasco), o resíduo exige que a razão de tentação
`|H_w(s, b)|·f_b/f_a` **não** tenha majorante mensurável finito. Na prática, ela explode em `b` num
conjunto de medida positiva.

**Exemplo em que a condição vale (hipótese, não formalizado).** Família normal de locação,
`f_b/f_a = exp((b − a)x − (b² − a²)/2)`, com o penhasco
`H_w(w, b) = exp(−w) + exp(b(1 − w))`. Com `s ≥ c` limitado inferiormente, o expoente é
quadrático negativo em `b`, então o supremo em `b` é finito para cada `x`. Ele é contínuo em
`x`, portanto mensurável.

**Ainda não feito.** `gap_noConeCover` não foi reestruturado: a condição suficiente não entrou
como caso na árvore. Ela só entra como fato derivado (`false_of_majorant`).

### 16.13. O majorante na árvore e um corolário sem `sorry` [provado em Lean, 02:03 de 17/12]

**Árvore.** `gap_noConeFirstBest` agora testa, com `R ≠ 0`, primeiro a condição do majorante
(`H_w(·, b) ≥ 0` para todo `b > a` em `A`, e `TemptationRatioMajorized s a`):

1. `R = 0` → `gap_coneRZero` (congelado).
2. `R ≠ 0` e condição do majorante → contradição (`false_of_majorant`).
3. `R ≠ 0` e cobertura → contradição (`false_of_coneFilterCovers`).
4. `R ≠ 0`, sem a condição e sem cobertura → `gap_noConeCover`.

`gap_noConeCover` ganhou a hipótese `hmaj` (negação da condição). É um gap nosso, não uma
definição da referência. Ele não muda o enunciado de nenhum teorema da referência. A hipótese é
redundante com `¬ ConeFilterCovers` (a condição implica cobertura), mas deixa explícito em que
modelos a dívida ainda vive.

**Corolário.** `valuable_of_informative_of_payoffUI_of_majorant` é uma proposta alternativa
sinalizada. Ele usa as hipóteses da referência sem `hunique`, mais `PayoffUINear a`, `R ≠ 0`,
`H_w ≥ 0` nas ações altas e `TemptationRatioMajorized s a`. Está **sem `sorry`**: o
`#print axioms` mostra só `propext`, `Classical.choice` e `Quot.sound`.

A prova refaz a análise de casos da cadeia
`gap_farActions` → `gap_cliffAboveMinPay` → … → `gap_noConeFirstBest`. Cada caso é fechado pelo
mesmo lema provado que o fecha lá: `of_routeFacts`, `lc_dominates_of_routeFAbove`,
`lc_dominates_of_safeBand`, `lch_dominates`, `lcm_dominates`, `lci_dominates`, `lcz_dominates`
e `lcz_dominates_firstBest`. Na folha entra `false_of_majorant`.

`hunique` não é usado por nenhum desses lemas; nos gaps ele só aparece porque é repassado. Por
isso foi omitido, o que torna o corolário mais forte.

**Leitura.** Sob payoff uniformemente integrável perto de `a`, utilidade não decrescente no
salário e razão de tentação `|H_w(s, b)|·f_b/f_a` com majorante mensurável, R1 vale sempre que
`R ≠ 0`. O que falta em geral:

- `R = 0` (**resolvido às 07:19 de 17/12**, seção 16.15: o corolário não pede mais `R ≠ 0`);
- razão de tentação sem majorante;
- `H_w < 0` em alguma ação alta;
- payoff não UI (pelo ramo `gap_noRouteWitness`). **Atualização (10:56 de 17/12):** com as
  rotas como hipótese, isso deixou de ser obstáculo (corolário `…_of_routeFacts_of_majorant`,
  seção 18; exemplo `esModel` com payoff não UI, seção 19.3).

### 16.14. Exemplo: família normal com o penhasco [provado em Lean, 02:25 de 17/12]

Arquivo `HolmstromProofs/H79R1NormalModel.lean`, sem `sorry`.

**Modelo.** Os campos são:

- `f(x, y, b) = φ(x − b)`: normal com média `b` e variância 1 (`gaussianPDFReal b 1` do Mathlib);
- `f_a = (x − b)·φ(x − b)`;
- `H = clH`, a utilidade do penhasco da seção 12;
- `A = (1, ∞)` e `G = id`.

Os lemas valem para **todo** modelo com esses campos e com `ν.map Prod.fst = volume`; o sinal `y`
e o resto de `ν` ficam livres. `nmModel` é um tal modelo, com `Y = Unit` e
`ν = volume ⊗ δ_()`.

**O que está provado.**

- `nm_payoffUI`: `PayoffUINear a` em toda ação `a`, com `r = 1`. Prova:
  - para `|b − a| < 1`, vale `max(|x| − N, 0) ≤ (x − b)²/N'`, com `N = N' + |a| + 1`;
  - a translação dá `∫ (x − b)² φ(x − b) = V`, a variância da normal padrão;
  - basta tomar `N' = V/ε + 1`.
- `nm_mono`: `H_w = exp(−w) + exp(b(1 − w)) ≥ 0`.
- `nm_majorized`: `TemptationRatioMajorized s a` para **todo** `s` mensurável e todo `a`. O
  majorante é

  `K = exp(−s + (x − a)²/2) + exp((1 − s + x)²/2 − x²/2 + (x − a)²/2)`.

  Ele sai de `b·m − b²/2 ≤ m²/2`, com `m = 1 − s + x`. É mensurável sem nenhuma hipótese de
  continuidade em `b`, porque não depende de `b`.
- `nm_R_pos`: `R = ∫ (x − k)(x − a)φ(x − a) > 0` para todo contrato constante `s ≡ k`. Prova:
  - `R = Var + (a − k)·E[x − a]`;
  - a média vem de `integral_id_gaussianReal`;
  - a positividade de `Var` vem do suporte `Ioi 0`.
- `nm_density`, `nmModel_principalConcave` e `nmModel_principalMarginalUtilityPos` (`G = id`).
  Os lemas da seção 12 dão `AgentRiskAverse`, `MarginalDisutilityPos` e `A` preconexo.
- `nmModel_majorantBranch`: em `nmModel`, para todo `a` e todo `k`, valem juntas as quatro
  hipóteses extras de `valuable_of_informative_of_payoffUI_of_majorant`:
  `PayoffUINear a`, `R ≠ 0`, `H_w ≥ 0` nas ações altas e `TemptationRatioMajorized`.

**O que não está provado.** As hipóteses da referência ficam de fora:

- `IsSecondBest`, `StrictlyInsideBand`, `AgentMarginalUtilityPosAt` etc.;
- a escolha bem separada e o crescimento quadrático;
- `DiffUnderIntegralAt`, `ZeroFreeAlongActions`, `IsInformative`, a classe da nota 21 e
  `FaNonpos`.

Um contrato constante nem está estritamente dentro da faixa `(c, d + x)` para todo `x`. Também
não foi mostrado `R ≠ 0` para um `s` geral, porque isso depende de `G` e de `s`. O exemplo mostra
que as quatro hipóteses extras são **compatíveis entre si** num modelo concreto, sem estar
vazias. Não mostra que o corolário se aplica a um contrato de segundo ótimo desse modelo.

**Leitura.** O majorante existe porque `log(f_b/f_a)` é quadrático e côncavo em `b` (família
exponencial normal) e domina o crescimento linear em `b` do expoente de `H_w`. Em famílias de
cauda mais pesada em `b`, como a de locação de Cauchy, essa conta muda.

**Atualização (07:19 de 17/12, seção 16.15).** O corolário não pede mais `R ≠ 0`.
`nmModel_majorantBranch` agora junta as três hipóteses extras para **todo `s` mensurável**, não
só para contratos constantes. `nm_R_pos` fica como fato auxiliar.

### 16.15. O subcaso `R = 0` sob cobertura; fusão das dívidas [provado em Lean, 07:19 de 17/12]

Arquivo `HolmstromProofs/H79R1ConeRZero.lean`, sem `sorry`. A folha `gap_coneRZero` foi
**removida**.

**Avaliação da proposta de caminhos (resumo).** A proposta discutida tinha três caminhos.

- **(1) Desacoplamento variacional.** A taxa `a(ε) − a` não é o gargalo: `aux_r1_caseC_loc` (da
  referência) já dá `|a' − a| ≤ (1 + 3/k)·t`. Com `R = 0`, a perda de segunda ordem é `O(t²)`.
  Mas `no16` (escore dependente de `y`) não é a hipótese que dá ganho de partilha de risco; o
  ganho precisa de `mrs` não constante. E o obstáculo real são as ações distantes: como
  `IntegratedTemptationBounded` falha, só as perturbações do cone de algum `Z ∈ 𝓕` são seguras.
- **(2) Reaproveitar o cone.** É o que funciona, sem direção nova, sob `ConeFilterCovers`.
- **(3) Plano B.** Sem cobertura, `R = 0` trava no mesmo ponto que `R ≠ 0`. A hipótese mínima
  extra é a mesma cobertura.

**Lemas.**

- `eq16At_of_antitone_scores` (movido para `H79R1ConeCover.lean`): colagem genérica. Se `W_n`
  decresce, `ν(⋂ W_n) = 0` e o escore é função de `x` fora de cada `W_n`, então `Eq16At a`.
  `eq16At_of_coneFilterCovers` passou a usá-lo (enunciado inalterado).
- `noCone_score_or_firstBest`: sem usar `R` nem `¬ ConeFirstBestAvailable`, cada `Z ∈ 𝓕` dá,
  fora de `Z`, o escore função de `x` **ou** `mrs ≡ α` com `Zᶜ` não nulo. O caso `w₂ ≡ 0` fora
  de `Z` cai no escore, com `φ = −κ`.
- `false_of_coneFilterCovers_of_RZero`: `R = 0` e cobertura dão contradição. Prova:
  1. tome as interseções parciais `W_n` da cobertura;
  2. o escore fora de `W_n` passa para `W_m` com `m ≤ n` (complemento menor);
  3. se o escore vale para todo `n`, a colagem dá `Eq16At a`, contra `no16`;
  4. senão, falha em algum `N`, e então em todo `n ≥ N`: vale o primeiro ótimo com constante
     `α_n` e `W_nᶜ` não nulo;
  5. todas as constantes são iguais a `α_N`, porque `W_Nᶜ ⊆ W_nᶜ` não é nulo; não é preciso
     continuidade da medida;
  6. os complementos cobrem q.c. o espaço, logo `mrs ≡ α_N` q.c. (Borch global);
  7. `R_pos` (referência, Proposição 1) dá `R > 0`, contra `R = 0`.
- `false_of_coneFilterCovers_all` e `false_of_majorant_all`: a mesma conclusão para qualquer
  sinal de `R` (`by_cases` entre o lema acima e as versões com `R ≠ 0`, que ficam).

**Árvore nova de `gap_noConeFirstBest`.**

1. Condição do majorante → contradição (`false_of_majorant_all`).
2. Cobertura → contradição (`false_of_coneFilterCovers_all`).
3. Sem condição e sem cobertura → `gap_noConeCover`, que **deixou de pedir `R ≠ 0`**. É uma
   mudança num gap nosso: a dívida fica mais forte (vale para todo `R`). Nenhuma definição da
   referência mudou.

As folhas com `sorry` de toda a árvore são agora **duas**: `gap_noConeCover` e
`gap_noRouteWitness`. `valuable_of_informative_of_payoffUI` depende só de `gap_noConeCover`.
(Desde 07:37 são três: `gap_noRouteWitness` virou `gap_routeIDegenerate` e `gap_noRouteE`, seção
17.)

**Corolário.** `valuable_of_informative_of_payoffUI_of_majorant` perdeu a hipótese `R ≠ 0`.
Ficam três hipóteses extras: `PayoffUINear a`, `H_w ≥ 0` nas ações altas e
`TemptationRatioMajorized s a`. Continua sem `sorry`.

**O que isto não prova.** `R = 0` sem cobertura **não** foi excluído; ele vive dentro de
`gap_noConeCover`. Sobra um núcleo `B` de medida positiva onde só se sabe `mrs ≤ α`.

**Por que a Proposição 1 não se estende sem cobertura (heurística, não formalizada).** Seja
`s_FB(x)` o contrato de Borch com constante `α`. Se `w ↦ G′(x − w)/H_w(w, a)` for estritamente
crescente (isso pede concavidade estrita de `H` em `w`, que não verifiquei em `AgentRiskAverse`),
então `mrs ≤ α` em `B` equivale a `s ≤ s_FB` em `B`. Decompondo,

`R = ∫ G(x − s_FB) f_a + ∫_B [G(x − s) − G(x − s_FB)] f_a`.

O primeiro termo é positivo por FOSD. No segundo, o colchete é `≥ 0`, mas se `B ⊆ {f_a < 0}` a
integral é negativa e pode cancelar o primeiro. A condição de primeira ordem do agente não
impede isso: baixar `s` onde `f_a < 0` até reforça o incentivo. Isso mostra que o argumento de
Borch/FOSD perde o controle do sinal. **Não** mostra que `R = 0` é compatível com todas as
hipóteses, porque o segundo ótimo (`IsSecondBest`) não foi usado.

**Esboço de contraexemplo local (não formalizado, não é contraexemplo de nada no Lean).** `B`
dentro de `{f_a < 0}`, `s < s_FB` em `B` calibrado para zerar a decomposição, sinal `y`
informativo só em `B` e razão de tentação explodindo uniformemente em `b` em `B` (para impedir a
cobertura). Como ignora o segundo ótimo, não refuta `gap_noConeCover`. Um contraexemplo global
exigiria resolver o problema de segundo ótimo, o que não é tratável aqui.

### 16.16. `gap_noConeCover` congelado [decisão, 07:37 de 17/12]

Depois de uma segunda avaliação externa, `gap_noConeCover` fica **congelado**. Leitura:

- **Núcleo essencial.** Com `ν` finita (ou trocando `ν` por uma probabilidade equivalente, se
  for σ-finita; não verifiquei se a estrutura da referência garante σ-finitude), uma sequência
  em `𝓕` que minimiza a medida da interseção dá `B* = ⋂ Z_n` com `ν(B*) > 0` e `B* ⊆ Z` q.c. para
  todo `Z ∈ 𝓕`. Para cada `C ⊆ B*` de medida positiva, existe alguma tripla `(γ, m, ρ)`,
  possivelmente dependente de `C`, em que a tentação de `C` é ilimitada. Com `R ≠ 0`, `y` só é
  informativo dentro de `B*`. Leitura não formalizada.
- **Nenhuma hipótese atual limita `H_w(s, b)` nas ações altas.** `RouteE`, `RouteI` e o
  crescimento quadrático são locais; o segundo ótimo limita o nível `∫ H(s, b) f_b`, não a
  derivada `H_w`.
- **Hipóteses que fecham a folha.** A utilidade separável e a cota uniforme de `H_w` em compactos
  de `w` **não são novas**: as duas dão o `RouteF` da referência (a cota é o próprio `RouteF`, a
  menos do extremo `c`), e o modelo nunca chega a `gap_farActions`. A única condição nova é o
  majorante mensurável (`TemptationRatioMajorized`, seção 16.12), cuja mensurabilidade poderia vir
  de continuidade de `b ↦ H_w(s, b)·f_b` e de um supremo sobre um denso enumerável. Logo, a folha só
  vive em modelos **não separáveis**, com `H_w` ilimitado em `b` (como o penhasco) e sem majorante
  mensurável.
- **Literatura (não verificada).** A técnica sem abordagem de primeira ordem (Grossman e Hart,
  1983; trabalhos de Chaigneau, Edmans e Gottlieb) usa utilidade separável e a mudança para
  unidades de utilidade, que lineariza as restrições de incentivo em todas as ações ao mesmo
  tempo. No modelo não separável `H(w, b)` isso não se transfere: uma loteria neutra em utilidade
  na ação `a` pode ser atraente numa ação `b` menos avessa ao risco. As referências exatas não foram
  conferidas.

## 17. As rotas `RouteE` e `RouteI` [provado em Lean, 07:37 de 17/12]

Arquivo `HolmstromProofs/H79R1RouteFacts.lean`, sem `sorry`. A antiga folha `gap_noRouteWitness`
foi **substituída**.

**O corte estava mal posto.** `gap_noRouteWitness` supunha que nenhuma das quatro testemunhas de
`RouteEIWitness` valia. Mas nenhum lema provado da árvore das ações distantes usa a testemunha
`hpay`: todos usam só `RouteE` e `RouteI`. A folha incluía, então, modelos em que as duas rotas
valem sem testemunha, e que podem seguir pela árvore inteira.

> **Atualização (10:56 de 17/12, seção 19).** Esses modelos podem ser raros: sob as hipóteses da
> referência, `RouteI` equivale a `PrincipalIntegrableNear` [provado], e com `H_w ≥ 0` `RouteE`
> dá a cauda superior UI [não verificado em Lean]. O corte por `RouteE ∧ RouteI` continua certo,
> porque é o que as provas usam, mas o ganho sobre as testemunhas é sobretudo de forma.

**Reestruturação.**

- `valuable_of_informative_candidate` testa agora `RouteE ∧ RouteI` diretamente. Com as duas
  rotas, segue `of_routeFacts` ou `gap_farActions`; sem elas, `gap_noRouteFacts`.
- `hpay` saiu de toda a cadeia `gap_farActions` … `gap_noConeCover`. Esses lemas são nossos;
  as dívidas ficam **mais gerais** (valem sem testemunha). Nenhum enunciado da referência mudou, e
  os corolários com payoff UI continuam obtendo as rotas da testemunha.
- `gap_noRouteFacts` é provado por casos: sem `RouteI`, vai para `gap_routeIDegenerate`; com
  `RouteI` e sem `RouteE`, vai para `gap_noRouteE`.

As folhas com `sorry` da árvore são agora três: `gap_noConeCover` (congelada),
`gap_routeIDegenerate` e `gap_noRouteE`.

**Lema 1 — `agentIntegrable_near_of_quad`.** A integral de Bochner de uma função não integrável é
`0` no Mathlib. As duas cotas quadráticas da referência dão

`EU(a) − K(b − a)² ≤ EU(b) ≤ EU(a) − k(b − a)²`.

Num `b` em que `H(s, b)·f_b` não é integrável, `EU(b) = 0`, logo `k(b − a)² ≤ EU(a) ≤ K(b − a)²`.
Isso é impossível para todo `b ≠ a` se `EU(a) ≤ 0`, e para `0 < |b − a| < √(EU(a)/K)` se
`EU(a) > 0`. Logo **a utilidade do agente é integrável numa vizinhança furada de `a`**, sem
hipótese extra.

**Lema 2 — `not_routeI_iff`.** `RouteI` é uma implicação cuja premissa é `R = 0` e
`principalEU(s, a) = 0`. Ela falha exatamente quando valem as duas igualdades e o payoff do
principal `G(x − s)·f_b` não é integrável em ações `b ≠ a` arbitrariamente próximas de `a`.

**Folha `gap_noRouteE`** (`RouteI` vale, `RouteE` falha). Pelo lema 1, o que falha não é
integrabilidade, é a **semicontinuidade superior de uma integral finita** em ações `b ≠ a` perto
de `a`: massa escapando para a cauda superior de `H(s(x), b)·f_b`. O sanduíche quadrático só
controla a continuidade **em** `a`. `RouteE` é o que garante ao agente uma melhor resposta exata
ao contrato perturbado (o máximo num compacto é atingido); sem ela, o supremo pode não ser
atingido, e `StrictlyParetoDominates` exige um argmax exato. É uma questão de regularidade, não de
informatividade. A hipótese natural que fecha é a própria semicontinuidade superior perto de `a`,
que o artigo supõe implicitamente; as quatro testemunhas a dão.

**Folha `gap_routeIDegenerate`** (`RouteI` falha). Análise (não formalizada):

- **Por que só este caso.** Valores-lixo `0` em ações `b_n → a` são compatíveis com a derivada
  de `principalEU` em `a` (de `DiffUnderIntegralAt`) só quando `principalEU(s, a) = 0` e `R = 0`.
  Se `principalEU(s, a) ≠ 0`, a continuidade em `a` daria `principalEU(b) ≠ 0`, logo
  integrabilidade, perto de `a`. Se `principalEU(s, a) = 0` e `R ≠ 0`, o quociente de Newton daria
  `principalEU(b) ≠ 0` perto de `a`. É exatamente a premissa de `RouteI`. (Formalizado às 10:56:
  `principalIntegrableNear_of_routeI`, seção 19.1.)
- **É um artefato de normalização.** As preferências do principal só estão definidas a menos de
  transformação afim de `G`. Trocar `G` por `G + κ`, com `κ ≠ 0`, dá um modelo economicamente
  idêntico em que `principalEU(s, a) ≠ 0`. Mas nesse modelo a hipótese `DiffUnderIntegralAt`
  **falha** (os valores-lixo `0` deixam de ser contínuos em `a`). Ou seja, a hipótese de derivação
  da referência só é satisfeita "por acaso" nesta normalização.
- **Não parece vazio.** Esboço: `f(·, b) = (1 − t)·f(·, a) + t·g` com `t = (b − a)² ≤ 1`, `g` uma
  densidade de cauda pesada (tipo Cauchy) e `G(x − s)` crescendo linearmente. Então
  `G(x − s)·f(·, b)` não é integrável para todo `b ≠ a`, a derivada em `a` não vê o termo
  quadrático, e `G` pode ser normalizada para
  `principalEU(s, a) = 0`; `R = 0` pede ajuste fino. O segundo ótimo não foi verificado, então isso
  não é contraexemplo.
- **O que fecharia.** Qualquer dominação construída perto de `(s, a)` precisa de payoff do
  principal integrável na nova ação `a′`, e a resposta do agente não é controlável a ponto de cair
  nos pontos integráveis. A hipótese natural é `PrincipalIntegrableNear` (já parte das
  testemunhas), ou reformular `DiffUnderIntegralAt` com valores em reais estendidos, o que muda a
  referência e não foi feito.

**Leitura do conjunto.** O desfecho honesto deste ramo é: **R1 vale sempre que `RouteE` e `RouteI`
valem**, salvo a folha congelada `gap_noConeCover`. As duas folhas novas são de regularidade e de
normalização, não de economia.

## 18. Corolários com as rotas como hipótese; folhas congeladas [provado em Lean, 07:57 de 17/12]

**Corolários** (em `HolmstromProofs/H79R1.lean`, propostas alternativas sinalizadas):

- `valuable_of_informative_of_routeFacts`: as hipóteses da referência **mais** `RouteE` e
  `RouteI`. A prova testa `RouteF`: com ele, `of_routeFacts`; sem ele, `gap_farActions`. A única
  dívida é `gap_noConeCover` [verificado com `#print axioms`: tem `sorryAx`, e a árvore não passa
  por `gap_noRouteFacts`].
- `valuable_of_informative_of_routeFacts_of_majorant`: as hipóteses da referência (sem `hunique`)
  **mais** `RouteE`, `RouteI`, `H_w ≥ 0` nas ações acima de `a` e `TemptationRatioMajorized s a`.
  Refaz a análise de casos de `gap_farActions` … `gap_noConeFirstBest` e fecha a folha com
  `false_of_majorant_all`. **Sem `sorry`** [verificado: só `propext`, `Classical.choice`,
  `Quot.sound`].

**Enfraquecimento de `PayoffUINear a`.** As duas versões com payoff UI
(`valuable_of_informative_of_payoffUI` e `…_of_payoffUI_of_majorant`) passaram a ser provadas como
casos das duas acima: `PayoffUINear a` dá uma testemunha (`routeEIWitness_of_payoffUI`), que dá as
duas rotas (`routeE_routeI_of_pay`). Os enunciados não mudaram. A hipótese nova é mais fraca, pois é
implicada por `PayoffUINear a`: qualquer uma das quatro testemunhas (payoff limitado, razão de
verossimilhança local limitada, utilidade limitada com principal integrável, cauda superior UI com
principal integrável) basta.

> **Correção (10:56 de 17/12).** O texto original dizia que bastariam "também modelos em que as
> rotas valem sem testemunha conhecida". Para o corolário **do majorante** isso não procede: sob as
> suas hipóteses, `RouteE ∧ RouteI` já dá a quarta testemunha (seção 19). O ganho sobre
> `PayoffUINear a` é real e passa pela terceira testemunha (exemplo da seção 19); o ganho sobre
> `RouteEIWitness` é só de forma.

**Folhas congeladas.** Ficam congeladas as três folhas com `sorry`:

- `gap_noConeCover` (seção 16.16);
- `gap_noRouteE` (seção 17): falha de semicontinuidade superior de uma integral finita, questão de
  existência de melhor resposta exata;
- `gap_routeIDegenerate` (seção 17): **decorre da convenção do Mathlib de que a integral de Bochner
  de uma função não integrável vale `0`**. Só sob essa convenção `principalEU(s, b) = 0` nas ações
  `b` não integráveis é compatível com a derivada que `DiffUnderIntegralAt` dá em `a`, e só quando
  `R = 0` e `principalEU(s, a) = 0`. Com `G + κ` (o mesmo principal, outra normalização) a hipótese
  de derivação falha. Não é um fenômeno econômico do modelo de Holmström.

## 19. As rotas diante das testemunhas: equivalência e exemplo separador [10:56 de 17/12]

Pergunta: `valuable_of_informative_of_routeFacts_of_majorant` (seção 18) é de fato mais geral que
as versões com testemunha? Resposta: **mais geral que `PayoffUINear a`, sim; mais geral que
`RouteEIWitness`, não**, sob as hipóteses do próprio corolário.

### 19.1. `RouteI` é `PrincipalIntegrableNear` [provado em Lean]

`routeI_iff_principalIntegrableNear` (`H79R1RouteFacts.lean`, sem `sorry`): sob
`DiffUnderIntegralAt` e a viabilidade de `(s, a)`, `RouteI ⇔ PrincipalIntegrableNear s a`. Vale
em **todos** os corolários, não só no do majorante. Seja `P(b) = principalEU(s, b)`:
`DiffUnderIntegralAt` dá `P` derivável dentro de `A` em `a`, com derivada `R`.

- Se `P(a) ≠ 0`: por continuidade, `P(b) ≠ 0` perto de `a`.
- Se `P(a) = 0` e `R ≠ 0`: pela inclinação `(P(b) − P(a))/(b − a) → R`, `P(b) ≠ 0` para `b ≠ a`
  perto de `a`.
- Nos dois casos, `G(x − s)·f_b` é integrável ali, porque uma integral não integrável vale `0`.
- Se `P(a) = 0` e `R = 0`: é a conclusão do próprio `RouteI`.
- Em `b = a`, é a viabilidade.

Consequência: a quarta testemunha (`UtilityUpperTailUI ∧ PrincipalIntegrableNear`) custa, além de
`RouteI`, só a cauda superior uniformemente integrável.

### 19.2. `RouteE` dá `UtilityUpperTailUI` sob `H_w ≥ 0` [observação matemática, NÃO verificada em Lean]

Hipóteses usadas: `H_w ≥ 0` nas ações acima de `a` (`hmono`), `H` decrescente na ação (`hH2`),
`s ≥ c` (`hband`), as cotas quadráticas (`hquad`, `hquadlb`), `RouteE`, e a continuidade de
`f(x, y, ·)` e `H(w, ·)` na ação (`hderiv`, `hH2`).

1. **Piso.** Para `b ≤ a + ρ`, `H(s, b) ≥ H(s, a + ρ)`, porque `H` é decrescente na ação. Como
   `a + ρ > a`, `H(·, a + ρ)` é não decrescente, então `H(s, a + ρ) ≥ H(c, a + ρ)`. O piso
   `L₀ = H(c, a + ρ)` vale em toda a janela `[a − ρ, a + ρ]`.
2. **Continuidade de `EU`.** Em `b₀ ≠ a` da janela, `RouteE` dá a semicontinuidade superior; Fatou
   com o piso dá a inferior. Em `a`, `hquad` dá `limsup EU(b) ≤ EU(a)` e Fatou dá a outra
   desigualdade. A integrabilidade perto de `a` vem de `agentIntegrable_near_of_quad`.
3. **Scheffé.** Seja `g_b = (H(s, b) − L₀)·f_b`. As três hipóteses do lema de Scheffé valem quando
   `b → b₀` na janela:
   - `g_b ≥ 0`;
   - `g_b → g_{b₀}` ponto a ponto, quase sempre;
   - `∫ g_b → ∫ g_{b₀}`, pelo passo 2 e porque `∫ f_b = 1`.
   Logo `b ↦ g_b` é contínua em `L¹` na janela.
4. **Compacidade.** A imagem de um compacto por uma função contínua em `L¹` é uniformemente
   integrável. Para `M₀ ≥ L₀`, `(H(s, b) − M₀)⁺·f_b ≤ g_b·1{H(s, a − ρ) > M₀}`, porque
   `H(s, b) ≤ H(s, a − ρ)`. Uma rede finita da janela em `L¹` dá `UtilityUpperTailUI`.

Com o 19.1, sob as hipóteses do corolário do majorante, `RouteE ∧ RouteI` dá a quarta testemunha.
Por isso o ganho daquele corolário sobre `RouteEIWitness` é só de forma. A formalização (Scheffé
mais compacidade em `L¹`) não foi feita, porque não fortalece R1.

**Sem `H_w ≥ 0`** (corolário `valuable_of_informative_of_routeFacts`, que ainda depende de
`gap_noConeCover`), o piso pode faltar e a separação parece possível. Esboço não verificado:
`H(w, b) = w − e^{−w} − ψ(b)·e^w`, com `ψ(b) = ((b − a)⁺)²`. Para `b > a`, `H(·, b)` sobe e depois
cai para `−∞`, e massas positiva e negativa podem escapar juntas e se cancelar em `EU(b)`.

### 19.3. Exemplo separador de `PayoffUINear` [provado em Lean, `H79R1EscapeModel.lean`]

`esModel`: payoff em `(0, ∞)`, `A = (1, 3)`, `a = 2`, contrato `s ≡ 2`, `H = clH`,
`G(z) = −e^{−z}`, densidade

`f(x, b) = (1 − τ)·e^{−x} + τ²·e^{−τx}`, com `τ = (b − 2)²`.

Em `b = 2` é `e^{−x}`. Em `b ≠ 2`, uma massa `τ` escapa para a média `1/τ`, e a média do payoff
salta `1`. `esModel_routeFactsMajorantBranch`, sem `sorry`, prova juntos:

- `¬ PayoffUINear 2`. Em `b = 2 + 1/m`, a massa que escapa além de `m²` dá à cauda
  `max(|x| − N, 0)` integral de pelo menos `e^{−1}/2 > 1/10`, qualquer que seja `N`.
- `RouteE`: com `s` constante, `EU(b) = clH(2, b)`, contínua.
- `RouteI`, via `PrincipalIntegrableNear`: `|G(x − 2)| ≤ e²` em `x > 0`.
- `H_w ≥ 0` em todas as ações.
- `TemptationRatioMajorized` com o majorante `2(1 + e^x)`: `H_w(2, b) ≤ 2` e
  `f(x, b) ≤ e^{−x} + 1 = (1 + e^x)·f(x, 2)`.
- A terceira testemunha (`UtilityBoundedNear ∧ PrincipalIntegrableNear`), coerente com o 19.2:
  o ganho passa por ela.

**No papel (não em Lean):** `DiffUnderIntegralAt` vale.
- `f_a(·, 2) = 0`, porque `τ'(2) = 0`.
- `P(b) = −e²·((1 − τ)/2 + τ²/(1 + τ))` é suave em `τ`, com derivada `0` em `b = 2`, igual a `R = 0`.
- As derivadas de `∫ f_b = 1`, de `∫ H(2, 2)·f_b = H(2, 2)` e da função de distribuição em `b = 2`
  são `0`.
- `G` limitada em `x > 0` é o que evita o salto da média: com `G = id`, `P` seria descontínua em
  `2` e a hipótese falharia.

**O que falha no exemplo** (hipóteses da referência):
- Com contrato constante, o agente escolhe a menor ação, então faltam as cotas quadráticas e o
  segundo ótimo.
- `F_a ≤ 0` também falha: a massa que escapa desce quando `b` cresce além de `2`. Uma família com
  `F_a ≤ 0` e payoff não UI exigiria caudas pesadas finamente ajustadas.

O exemplo mostra que as hipóteses extras do corolário são compatíveis sem payoff UI. Não mostra
que o corolário se aplica a um contrato de segundo ótimo deste modelo, a mesma ressalva do exemplo
normal (seção 16.14).

### 19.4. Checagem mecânica das dependências [verificado em Lean]

`Checks.lean` tem os comandos `#assert_depends` e `#assert_not_depends`. Eles percorrem,
transitivamente, as constantes usadas nos tipos e nos valores (teoremas, definições, opacos) e dão
erro se a expectativa falhar. Verificado:

- `valuable_of_informative_of_routeFacts` e `valuable_of_informative_of_payoffUI` **não** dependem
  de `gap_noRouteFacts`, `gap_routeIDegenerate` nem `gap_noRouteE`;
- os dois dependem de `gap_noConeCover`;
- controle positivo: `valuable_of_informative_candidate` depende das quatro.

A primeira versão do verificador lia só `ConstantInfo.value?`, que não devolve o corpo dos
teoremas: as asserções negativas passavam sem checar nada. Os controles positivos acusaram o erro.
A versão final lê os valores explicitamente.

## 20. Ataque ao núcleo `gap_noConeCover` no papel [11:16 de 17/12; nada aqui está em Lean]

Status de cada item marcado no título ou no texto. Nenhuma linha de Lean mudou.

### 20.1. O que a folha diz

Além de todas as hipóteses de R1 e das negações dos casos anteriores, a folha diz que nenhuma
sequência de conjuntos com tentação em cone limitada tem interseção nula. Com `ν` σ-finita há um
**núcleo** `B*` de medida positiva tal que todo subconjunto de medida positiva de `B*` é
"selvagem": a tentação `sup_b ∫_C |H_w(s, b)| f_b` explode nas ações altas para alguma faixa
`(γ, m, ρ)` (seção 16.16). Fora de `B*`, o certificado de Farkas e a colagem dão o escore como
função de `x` (ramo `R ≠ 0`) ou o primeiro ótimo (ramo `R = 0`). O sinal `y` só é útil dentro de
`B*`, e baixar pagamento em `B*` sozinho não basta.

**Hipótese de trabalho:** `H_w(·, b) ≥ 0` nas ações altas. Sem ela, os argumentos abaixo valem
com `|H_w|` nos pesos e o sinal de `H_w` carregado nos termos lineares.

### 20.2. Observação-chave: a cota tangente tem sinal [argumento no papel]

`lcz_delta_le` usa a tangente `H(σ, b) − H(s, b) ≤ (σ − s)·H_w(s, b)` (`tangent_le`, válida para
qualquer sinal de `σ − s`), mas depois majora `σ − s` pelo módulo, `|σ − s| ≤ K|t|C`, e separa os
estados por sinal. Isso joga fora o cancelamento entre estados em que o pagamento sobe e estados
em que ele desce.

Mantendo o sinal: a perturbação da referência é `σ_t = H(·, a)⁻¹(H(s, a) + tη)`. Pelo valor
médio, `σ_t − s = tη / H_w(ξ, a)` com `ξ` entre `s` e `σ_t`. No conjunto bom `H_w(·, a) ≥ 1/K`, e
`H_w(·, a)` é contínua no compacto de salários, logo
`|σ_t − s − tη/H_w(s, a)| ≤ ε_t·t|η|/H_w(s, a)`, com `ε_t → 0` uniformemente. Com o peso

`w_b := H_w(s, b)·f_b / H_w(s, a)` (no conjunto bom),

a tangente dá, para toda ação alta `b`,

`EU_σ(b) − EU_s(b) ≤ t·[∫ η w_b + ε_t ∫ |η| w_b]`.

**Cone direcional.** Para `θ > 0`, seja

`K_θ := {η teste : sup_{b ≥ a+ρ} ∫ (η w_b + θ|η| w_b) < ∞ para todo ρ > 0}`.

`η ↦ ∫ (η + θ|η|) w_b` é sublinear, então `K_θ` é um cone convexo. A união `K_* = ⋃_θ K_θ` também
é, porque `K_θ` cresce quando `θ` diminui.

**Exclusão das ações distantes para `η ∈ K_θ`** [esboço]. Para `t` com `ε_t ≤ θ`,
`EU_σ(b) ≤ EU_s(b) + t·C_η` em toda ação `b ≥ a + ρ`. Por `hsep`,
`EU_s(b) ≤ EU_s(a) − δ(ρ)`, e `EU_σ(a) ≥ EU_s(a) − O(t)`, então para `t` pequeno nenhuma ação
`b ≥ a + ρ` é melhor resposta. Abaixo de `a`, vale `far_below`. É a estrutura de
`lcz_far_excluded`, com a cota linear com sinal no lugar da cota por partes.

**`K_θ` contém todos os cones antigos.** Se `Z ∈ 𝓕` e `η ≤ 0` em `Z`, então em `Z`
`η w_b + θ|η| w_b = −(1 − θ)|η| w_b ≤ 0`, e fora de `Z` o integrando é limitado pela tentação de
`Zᶜ`. Logo `K(Z) ⊆ K_θ` para `θ < 1`. O novo cone ganha direções **com cancelamento**: subir o
pagamento num conjunto selvagem `C` e baixar num conjunto selvagem `D` cuja tentação domina a de
`C`.

**Por que `θ > 0` e não `θ = 0`.** O termo de segunda ordem `ε_t ∫ |η| w_b` multiplica uma
tentação que explode. Com `θ = 0`, o cancelamento exato `∫ η w_b ≤ C` não absorve esse erro.
Alternativa equivalente: perturbar em dinheiro (`σ = s + tη/H_w(s, a)`), em que a tangente é
exata. Mas isso pede refazer a expansão perto de `a` que a referência faz em utilidade.

### 20.3. Tricotomia em `K_*` e leitura do certificado [esboço]

`cone_alternative` (seção 16) é de dimensão finita: só usa que a imagem do cone por
`(ℓ₁, ℓ₂, ℓ₃)` é um cone convexo de `ℝ³`, mais uma direção `η₀` com `±η₀` no cone e
`ℓ₂ η₀ = 1`. Ela vale para `K_*` sem dualidade `L¹/L^∞`. Dá o caso (A), uma direção de melhora em
`K_*` que fecha como em `lcz_dominates_caseA`, ou o certificado (F): `ψ₁ ≤ 0 ≤ ψ₃` e `ψ₂` com
`∫ g η ≥ 0` para todo `η ∈ K_*`, onde `g = ψ₁ f + ψ₂ (f_a + κ f) + ψ₃ mrs·f`.

O que (F) diz depende de testar `g` com elementos de `K_*`:

- `η = −1_D`: `g ≤ 0` q.c.;
- `η` suportada num conjunto manso (fora de algum `Z ∈ 𝓕`), com qualquer sinal: `g = 0` ali;
- **o novo:** `η = 1_C − λ 1_D`, com `C, D ⊆ B*` e `λ` grande o bastante para que
  `η ∈ K_θ`. Isso dá `∫_C |g| ≤ λ ∫_D |g|`.

### 20.4. Perfil de tentação estável: o núcleo fecha [esboço]

**Hipótese** (`TemptationProfileStable`, a sinalizar como proposta). Existem `q ≥ 0` mensurável,
`T(b) → ∞` e `C₀` com `∫ |w_b − T(b) q| ≤ C₀` nas ações altas. Ou seja, a tentação cresce sem
limite, mas **sempre com o mesmo perfil** `q`, a menos de um resto limitado.

Então `∫ (η + θ|η|) w_b = T(b)·∫ (η + θ|η|) q + O(‖η‖_∞)`, e
`K_θ ⊇ {η : ∫ (η + θ|η|) q < 0}`. Testando com `1_C − λ 1_D` e fazendo `θ → 0`:

`|g|(C)/q(C) ≤ |g|(D)/q(D)` para todos `C, D ⊆ {q > 0}`, logo `g = −c·q` com `c ≥ 0`. Onde
`q = 0`, a direção com qualquer sinal fica em `K_θ` (o termo principal some), e `g = 0` ali, o
que é coerente.

**Caso `q = φ(x)·f` (razão assintótica função de `x`).** Com `ψ₂ ≠ 0`:
`ψ₂ (f_a/f + κ) = −ψ₁ − ψ₃ mrs − cφ(x)`, função só de `x`, em quase todo ponto. Isso é
`Eq16At a`, que contradiz `no16`. **O núcleo fecha nesse caso.**

**Exemplo da seção 15 (lombada estável abaixo do penhasco).** Na versão em que a massa sob `b`
nos estados pagos `1 − δ(x) < 1` é `≈ b e^{−bδ(x)} f`, vale `H_w(s, b) ≈ e^{bδ(x)}`, então
`w_b ≈ b·f/H_w(s, a)` em `B* = {s(x) < 1} × Y`. É um perfil estável com
`φ(x) = 1_{s(x) < 1}/H_w(s(x), a)`, função só de `x`. O mecanismo da seção 15, o primeiro em que a perturbação local quebrava de
verdade, **deixa de ser obstáculo**: subir num ponto de `B*` e baixar em outro ponto de `B*`, na
proporção certa, não tenta nenhuma ação alta.

**O que sobra com perfil estável:**

1. **`q/f` depende de `y`** e o certificado `g = −cq` se encaixa na forma
   `ψ₁ f + ψ₂ (f_a + κ f) + ψ₃ mrs·f`. Isso exige `q/f = −(ψ₁ + ψ₂(ℓ + κ(x)) + ψ₃ mrs(x))/c`, com
   `ℓ = f_a/f`: a razão de tentação assintótica teria de ser **afim no escore**, com coeficientes
   que só dependem de `x`. É uma coincidência não genérica, mas não excluída pelas hipóteses.
2. **`ψ₂ = 0`.** Então `mrs = (−ψ₁ − cφ(x))/ψ₃`: uma regra de Borch modificada, em que a
   restrição de incentivo "no infinito" age como uma restrição ativa com razão de verossimilhança
   `φ(x)`. A restrição local (o multiplicador `μ`) não pesa. É o análogo exato de `μ = 0`. Com
   `R ≠ 0`, mover a ação (como no caso C) deve fechar; com `R = 0`, não sei. **Este é o mecanismo
   econômico pelo qual R1 poderia falhar:** a restrição de incentivo ativa é contra ações
   arbitrariamente altas, e a razão de verossimilhança dela não depende de `y`.

### 20.5. O resíduo verdadeiro: tentação errante [hipótese]

O perfil estável falha quando a tentação normalizada `w_b / T(b)` **não converge**: ela se
concentra em conjuntos `A_b` de medida pequena que **varrem** `B*` à medida que `b` cresce (como a
sequência "máquina de escrever"). Então, para qualquer `η` positiva num subconjunto de `B*` de
medida positiva, há ações `b` com `A_b` dentro desse subconjunto, e `∫ η w_b ≈ T(b)·(média de η
em A_b) → ∞`. O cone `K_*` volta a ser, essencialmente, `{η ≤ 0 em B*}`, o cone antigo, e o
certificado antigo vale.

**Esboço de modelo** (não verificado contra as hipóteses de R1). Utilidade do penhasco
(`clH`); pagamento `1 − δ` em `B*`; sob a ação `b`, uma lombada de massa `≈ p·b·e^{−bδ}`
concentrada num `A_b` que varre `B*`; `y` informativo só dentro de `B*`, com (16) unilateral em
`B*`. A punição da lombada é `≈ p` e o ganho de qualquer subida `τ > 0` em `A_b` é
`≈ p(1 − e^{−bτ}) → p`. Se `p` é maior que a folga `δ₀` de `hsep`, toda perturbação local que sobe
algum pagamento em `B*` atrai alguma ação alta, por menor que seja `t`.

**Cota não linear também não salva.** A alternativa à cota linear é limitar o ganho pela punição,
`∫_S [H(s + τ, b) − H(s, b)] f_b ≤ ∫_S (T − H(s, b)) f_b`, e escolher o suporte `S` pequeno. Isso
fecharia se a punição fosse uniformemente absolutamente contínua nas ações altas (subconjuntos
pequenos, punição pequena) e se o `x` não tivesse átomos (para achar um pedaço pequeno ainda
informativo). Na tentação errante, a punição `≈ p` se concentra em `A_b`, e essa continuidade
uniforme falha exatamente.

### 20.6. Veredito desta rodada

- **Fecha no papel** (a formalizar): o núcleo com perfil de tentação estável e razão
  assintótica função de `x`. Isso inclui o mecanismo da seção 15.
- **Não fecha, e é candidato genuíno a falha de R1 na versão formal:**
  - (i) perfil estável com `ψ₂ = 0` e `R = 0`, isto é, restrição ativa "no infinito" com razão
    de verossimilhança que não depende de `y` (seção 20.4, item 2);
  - (ii) tentação errante (seção 20.5).
  Nos dois casos, as perturbações **só em `x`** também ficam bloqueadas. Logo `s` pode ser segundo
  ótimo **sem** satisfazer a condição de primeira ordem de Holmström. A versão formal (melhor
  resposta exata, ações em `A` ilimitado) é mais forte que a do artigo (abordagem de primeira
  ordem), e é aí que ela pode quebrar.
- **Não é contraexemplo.** Refutar R1 exige mostrar que **nenhum** contrato `σ(x, y)`, local ou
  não, domina `s`. Isso pede resolver o problema de segundo ótimo com `y`, e nenhuma das duas
  construções acima o faz. Também não verifiquei que os esboços satisfazem `IsSecondBest`, as cotas
  quadráticas e `F_a ≤ 0`.

**Plano de formalização do caso que fecha** (custo estimado entre os maiores do projeto):

1. expansão de primeira ordem de `σ_t − s` com erro relativo uniforme no conjunto bom;
2. `lcθ_far_excluded`: exclusão para `η ∈ K_θ` (cópia de `lcz_far_excluded` com a cota com sinal);
3. versão de `aux_cone_trichotomy` para um cone convexo geral de funções-teste;
4. leitura do certificado sob `TemptationProfileStable` com `q = φ(x) f`, chegando a `Eq16At a`;
5. novo corte na árvore: `gap_noConeCover` dividido em "perfil estável" (provado) e o resto.

> **Atualização (23:56 de 17/12).** O plano foi executado por outro caminho, mais curto: ver a
> seção 21. Não houve cone geral `K_θ` nem leitura do certificado por `1_C − λ 1_D`.

## 21. Perfil de tentação estável em Lean [23:56 de 17/12; provado em Lean]

Arquivo `HolmstromProofs/H79R1Stable.lean`. Tudo desta seção está compilado e sem `sorry`
[verificado com `#print axioms`: 20 lemas novos só com `propext`, `Classical.choice` e
`Quot.sound`], salvo a folha nova `gap_stableSpanned`.

### 21.1. O que mudou em relação ao plano da seção 20

- **Sem cone geral.** A hipótese de perfil estável já diz quais direções servem: as com
  `∫ η q̃ < 0`, onde `q̃ := q/U'(s)` e `U = H(·, a)` (`stableWeight`). A exclusão das ações
  distantes é provada direção a direção. A tricotomia vira uma **alternativa de quatro
  funcionais** (Gordan na imagem em `ℝ³`; `four_alternative`, `aux_four_alternative`), com a mesma
  prova de `cone_alternative` (Hahn–Banach aberto) e sem precisar de uma direção `η₀` com
  `ℓ₂ η₀ = 1`: o certificado sai como identidade, com `ψ₂` lido da decomposição de `η`.
- **Expansão com sinal sem valor médio** (`lcs_expand`). Pela concavidade de `U`, as tangentes em
  `s` e em `σ` dão `(σ − s)·U'(σ) ≤ tη ≤ (σ − s)·U'(s)`. Logo
  `0 ≤ (σ − s)·U'(s) − tη ≤ (σ − s)·(U'(s) − U'(σ)) ≤ ε·|t|·|η|`: a última desigualdade usa a
  continuidade uniforme de `U'` no compacto `[c, d + K + 1]` e `|σ − s| ≤ K|t||η|`.
- **Faixas de pagamento.** A hipótese é feita por faixas `{s ∈ [c + γ, m]}`, como
  `IntegratedTemptationBounded`. O conjunto bom de nível `n` fica dentro da faixa
  `[c + 1/K, d + K]`.

### 21.2. A hipótese de caso (proposta, sinalizada)

`TemptationProfileStable s a q`: `q` mensurável, `q ≥ 0` q.c., integrável em cada faixa. Para cada
faixa e cada `ρ > 0` existe `C₀` tal que toda ação `b ≥ a + ρ` tem um `T(b) ≥ 0` com
`∫_faixa |H_w(s, b)·f_b − T(b)·q| ≤ C₀`. A tentação pode explodir (`T(b) → ∞`), mas sempre com o
mesmo perfil `q`, a menos de um resto de integral limitada.

É uma hipótese de **caso**: entra num `by_cases` da árvore e não é hipótese nova de R1. Com
`q = 0` ela dá `IntegratedTemptationBounded` (`lcs_integratedTemptationBounded_of_zero`). Logo, no
resíduo (`¬ IntegratedTemptationBounded`), nenhum perfil estável se anula q.c.
(`lcs_profile_nonzero`).

### 21.3. Cadeia provada

1. `lcs_expand`: expansão com sinal (21.1).
2. `lcs_real_bound` (desigualdade pontual) e `lcs_delta_le`. Para `t ≥ 0`:
   `EU_σ(b) − EU_s(b) ≤ t·(T(b)·(∫ η q̃ + ε ∫ |η| q̃) + 2CK ∫ |r_b|)`, com
   `r_b = 1_faixa (H_w(s, b) f_b − T(b) q)`. Usa a tangente de `H(·, b)` em `s` e
   `v_b = T q + r_b`.
3. `lcs_far_excluded`: se `∫ η q̃ < 0`, escolha `ε = min(1, −∫ η q̃ / (|∫ |η| q̃| + 1))`. O termo
   `T(b)·(…)` fica `≤ 0`, e a exclusão segue como em `lci_far_excluded` (`lcFarExclPos`, só
   `t ≥ 0`). Abaixo de `a` vale `far_below`.
4. `lcs_dominates_caseA`: direção com `ℓ₁ > 0`, `ℓ₂ = 0`, `ℓ₃ < 0` e `ℓ₄ := ∫ η q̃ < 0` domina,
   por `lc_dominates_caseA'`.
5. `lcs_direction_or_certificate`: ou essa direção existe, ou vale `StableCertificate`:
   `ψ₁ f_a + ψ₂ (f_a' + κ f_a) + ψ₃ mrs·f_a + ψ₄ q̃ = 0` q.c., com `ψ₁ ≤ 0 ≤ ψ₃`, `ψ₄ ≥ 0` e
   `(ψ₁, ψ₃, ψ₄) ≠ 0`.
6. `lcs_certificate_cases`:
   - `ψ₄ = 0`: é um certificado de Farkas com `Z = ∅`. `coneCertificate_cases` e `no16` dão
     Borch global, `mrs ≡ α` q.c. (`f_a' + κ f_a ≡ 0` e escore função de `x` caem em `no16`;
     `lcs_not_score`).
   - `ψ₄ > 0`: `q̃` é gerado por `f_a`, `f_a' + κ f_a` e `mrs·f_a`.
7. `lcs_borch_dominates_or_spanned`: com Borch global, `R_pos` dá `α > 0` e `R > 0`. A alternativa
   de quatro funcionais com pesos `(f_a' + κ f_a, f_a, q̃, q̃)` dá uma de duas coisas:
   - uma direção do caso C (`∫ η f_a = 0`, `∫ η (f_a' + κ f_a) = 1`, `∫ η q̃ < 0`), que domina
     por `lcz_dominates_caseC` com a exclusão do item 3;
   - ou `q̃ = β₁ f_a + β₂ (f_a' + κ f_a)` com `β₂ ≥ 0`.

   Quando `f_a' + κ f_a` é múltiplo de `f_a`, vale `Eq16At`, contra `no16`. **Isso fecha, sob
   perfil estável, o subcaso de Borch global**, inclusive com `R = 0` antes do `R_pos`; na seção
   20.4 ele ficava em aberto.
8. `lcs_dominates_or_spanned` e `lcs_dominates_of_notSpanned`: um perfil estável **não gerado**
   dá R1.
9. `lcs_spanned_payoffOnly`: se `q = φ(x)·f_a` e `q̃` é gerado, o coeficiente de
   `f_a' + κ f_a` é zero (senão o escore é função de `x`). Sobra a **regra de Borch modificada**
   `φ(x)/U'(s(x)) = γ₁ + γ₃·mrs(x)` q.c. É o item 2 da seção 20.4, agora provado.

### 21.4. Novo corte da árvore

`gap_noConeCover` deixa de ser folha e é provado por `by_cases` em
`∃ q, TemptationProfileStable s a q ∧ ¬ StableProfileSpanned s a q`:

- se vale, fecha por `lcs_dominates_of_notSpanned`;
- se não, vai para `gap_stableSpanned`, a nova folha com `sorry`. Ela tem todas as hipóteses de
  `gap_noConeCover` e mais `hSS : ∀ q, TemptationProfileStable s a q → StableProfileSpanned s a q`.

Corolário novo, sem `sorry`: `valuable_of_informative_of_routeFacts_of_stableProfile`. É uma
proposta alternativa sinalizada: `RouteE`, `RouteI` e um perfil estável não gerado, sem precisar de
nenhum caso de `gap_farActions`.

Checagens [verificado em `Checks.lean`]:

- `gap_noConeCover` usa `lcs_dominates_of_notSpanned` e `gap_stableSpanned`;
- `…_of_routeFacts` e `…_of_payoffUI` dependem de `gap_stableSpanned` e não das folhas de rota;
- `…_of_stableProfile` não depende de `gap_stableSpanned`.

`lake build` passa com 8602 jobs. Os únicos avisos de `sorry` são a referência (`:31`) e
`H79R1.lean` nas linhas 200, 499 e 525 (`gap_stableSpanned`, `gap_routeIDegenerate`,
`gap_noRouteE`).

### 21.5. O que sobra em `gap_stableSpanned`

- **(i) Tentação errante** (seção 20.5): não há perfil estável, e `hSS` é vacuosa. Nada mudou
  aqui.
- **(ii) Tentação alinhada**: há perfis estáveis, e todos são gerados:
  `q̃ = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a`.
  - Sinais que a prova produz: `γ₁ ≥ 0 ≥ γ₃` (certificado com `ψ₄ > 0`), ou, com Borch global,
    `γ₃ = 0` e `γ₂ ≥ 0`. `StableProfileSpanned` não guarda os sinais. (Atualização, 01:09 de
    18/12: agora guarda; seção 24.1.)
  - Em ambos os casos, toda direção do caso A tem `∫ η q̃ ≥ 0`: subir a utilidade do agente em
    `a` sem mexer na condição de primeira ordem também sobe a tentação no infinito.
  - Para perfis só de `x`, o resíduo é a regra de Borch modificada do item 9.

Leitura econômica de (ii), como hipótese: a restrição de incentivo que pesa é a contra ações
arbitrariamente altas, e a forma limite das densidades dessas ações (dividida por `U'(s)`) cai no
espaço gerado pelos três objetos locais em `a`. É não genérico, mas não está excluído.

Por que o método local não fecha (ii): se a folga `EU_s(a) − EU_s(b)` não cresce com `T(b)`, a
perturbação `t·T(b)·∫ η q̃` torna alguma ação distante melhor resposta para todo `t > 0`. Fechar
pediria um argumento global, ou uma hipótese como `EU_s(a) − EU_s(b) ≥ c·T(b)` nas ações altas.
Esta última **não foi formalizada**.

### 21.6. Veredito desta rodada

- **Fechado em Lean:**
  - o núcleo com perfil estável não gerado, o que inclui o mecanismo da seção 15;
  - o subcaso de Borch global sob perfil estável, exceto se `q̃` for gerado por `f_a` e
    `f_a' + κ f_a`.
- **Continua aberto:** tentação errante, e tentação alinhada (perfis estáveis todos gerados).
- **Não é contraexemplo.** Nenhuma construção nova foi feita. As ressalvas da seção 20.6 valem.

**Próximos passos possíveis:**

1. Hipótese de folga proporcional (`EU_s(a) − EU_s(b) ≥ c·T(b)`). Fecharia (ii) com a mesma
   cadeia: a exclusão não pede `∫ η q̃ < 0` se a folga cresce como a tentação.
2. Guardar os sinais em `StableProfileSpanned`, para isolar o caso `γ₁ ≥ 0 ≥ γ₃`.
3. Atacar a tentação errante com uma cota não linear e continuidade absoluta uniforme (seção
   20.5).

> Atualização (00:09 de 18/12): o passo 1 foi feito numa forma mais geral, sem perfil (seção 22).
> Atualização (01:09 de 18/12): o passo 2 foi feito, e os sinais foram usados para mover a ação
> sem Borch (seção 24).

## 22. Tentação limitada pela folga [00:09 de 18/12; provado em Lean]

Arquivo `HolmstromProofs/H79R1Slack.lean`, sem `sorry`.

### 22.1. A ideia

Em `lci_delta_le` (seção 15), o ganho de uma ação alta `b` sob a perturbação é no máximo
`K·|t|·C·∫_faixa |H_w(s, b)|·f_b`. A seção 15 comparava esse ganho com a folga uniforme `δ(ρ)`
de `AgentChoiceWellSeparated`, e por isso pedia a tentação integrada limitada. Basta compará-lo
com a folga da própria ação, `folga(b) = EU_s(a) − EU_s(b) ≥ δ(ρ)`:

- se `∫_faixa |H_w(s, b)|·f_b ≤ L·folga(b)`, então para `|t|` pequeno (sem depender de `b`) o
  ganho é no máximo `folga(b)/2`;
- a perda em `a` é no máximo `C·|t| ≤ δ/4 ≤ folga(b)/4`;
- logo `EU_σ(b) ≤ EU_σ(a) − folga(b)/4 < EU_σ(a)`, e a ação `b` fica excluída.

Abaixo de `a`, vale `far_below` da referência, como antes.

### 22.2. A hipótese de caso (proposta, sinalizada)

`TemptationSlackBounded s a`: para toda faixa de pagamento `{s(x) ∈ [c + γ, m]}` e todo
`ρ > 0`, existe `L` tal que, para toda ação `b ≥ a + ρ`,
`∫_faixa |∂H/∂w (s, b)|·f_b ≤ L·(EU_s(a) − EU_s(b))`.

- A tentação integrada limitada (seção 15) implica esta condição
  (`temptationSlackBounded_of_integrated`), porque a folga é pelo menos `δ(ρ) > 0`.
- A recíproca é falsa em geral. A tentação pode explodir, desde que as ações altas também
  fiquem cada vez piores sob `s`.
- Exemplo no papel [esboço, não verificado em Lean]: `H(w, b) = g(b)·U(w) − V(b)`, com `U`
  limitada acima nos pagamentos de `s`, digamos por `Ū`. A tentação da faixa é no máximo
  `g(b)·max U'`, e a folga é pelo menos `V(b) − g(b)·Ū + EU_s(a)`. Se `V(b) ≥ (Ū + 1)·g(b)`
  nas ações altas, a condição vale mesmo com `g(b) → ∞`.
- Com perfil estável (seção 21), a hipótese `EU_s(a) − EU_s(b) ≥ c·T(b)` do passo 1 da seção 21.6
  implica esta condição: `∫ |w_b| ≤ T(b)·∫ q + ∫ |r_b| ≤ folga(b)·∫ q / c + C₀`, e `C₀ ≤
  C₀·folga(b)/δ`.

### 22.3. Cadeia provada

- `temptationSlackBounded_of_integrated`: a implicação acima.
- `lct_far_excluded`: com `TemptationSlackBounded`, **toda** direção limitada que vive num
  conjunto bom exclui as ações distantes (`lcFarExcl`, bilateral). Mesma estrutura de
  `lci_far_excluded`.
- `lct_dominates`: R1 com `RouteE`, `RouteI` e `TemptationSlackBounded`. Usa a tricotomia da
  referência (casos A e C), como `lci_dominates`.
- Corolário `valuable_of_informative_of_routeFacts_of_slack` (proposta alternativa, sem
  `sorry`).

### 22.4. Novo corte da árvore e checagens

`gap_stableSpanned` passou a ser provado por casos. Com `TemptationSlackBounded`, fecha por
`lct_dominates`; senão, vai para a nova folha `gap_temptationOutrunsSlack`, que tem todas as
hipóteses de `gap_stableSpanned` mais `¬ TemptationSlackBounded s a`.

Checagens [verificado]:

- `lake build` passa (8603 jobs). Avisos de `sorry` só na referência e nas três folhas.
- `Checks.lean`: os 4 lemas novos e o corolário usam só `propext`, `Classical.choice` e
  `Quot.sound`. As 18 asserções de dependência passam. Novas: `gap_stableSpanned` usa
  `lct_dominates` e `gap_temptationOutrunsSlack`, e os corolários `…_of_stableProfile` e
  `…_of_slack` não dependem de `gap_temptationOutrunsSlack`.

### 22.5. O que sobra em `gap_temptationOutrunsSlack`

As mesmas duas situações da seção 21.5, agora com a tentação crescendo mais rápido que a folga
em alguma faixa:

- **(i) Tentação errante**, sem perfil estável;
- **(ii) Tentação alinhada**, com todos os perfis estáveis gerados.

O caso (ii) com folga proporcional a `T(b)` saiu do resíduo (seção 22.2).

### 22.6. Próximo passo: perfil estável com resto da ordem da folga

As duas condições se combinam. Se `w_b = T(b)·q + r_b` com `∫ |r_b| ≤ L·folga(b)` (em vez de
limitado), a cota da seção 21 dá, ao longo de uma direção com `∫ η q̃ < 0`:

`ganho(b) ≤ t·T(b)·(∫ η q̃ + ε ∫ |η| q̃) + 2CK·t·L·folga(b) ≤ 2CKL·t·folga(b)`,

que fica abaixo de `folga(b)/2` para `t` pequeno. O perfil nulo `q = 0` é então exatamente
`TemptationSlackBounded`.

> Atualização (00:22 de 18/12): feito na seção 23.

## 23. Perfil estável com resto da ordem da folga [00:22 de 18/12; provado em Lean]

A combinação da seção 22.6 foi feita mudando a definição de `TemptationProfileStable`, que é
nossa (seção 21), não da referência. A cota do resto passou de `∫ |r_b| ≤ C₀` para
`∫ |r_b| ≤ C₀·(EU_s(a) − EU_s(b))`.

- A versão antiga ficou como `TemptationProfileStableBounded` e implica a nova
  (`temptationProfileStable_of_bounded`), porque a folga é pelo menos `δ(ρ) > 0`. Logo, todo
  perfil estável da seção 21 continua estável, e o caso fechado só cresceu.
- `lcs_far_excluded` foi refeito como na seção 22.1. O termo `T(b)·q` é pago pela direção
  (`∫ η q̃ < 0`), e o resto custa no máximo `2CKC₀·t·folga(b) ≤ folga(b)/2` para `t` pequeno.
- `lcs_integratedTemptationBounded_of_zero` virou `lcs_temptationSlackBounded_of_zero`: um perfil
  estável nulo dá `TemptationSlackBounded`. `lcs_profile_nonzero` passou a usar
  `¬ TemptationSlackBounded`.
- A árvore não mudou de forma: `gap_noConeCover` → `gap_stableSpanned` →
  `gap_temptationOutrunsSlack`. Mas a hipótese `hSS` ("todo perfil estável é gerado") vale agora
  para mais perfis, e a folha ficou menor.

Checagens [verificado]: `lake build` passa (8603 jobs); em `Checks.lean`, os lemas novos e
renomeados usam só os três axiomas padrão, e as 18 asserções de dependência continuam passando.

O que sobra em `gap_temptationOutrunsSlack`, com a definição nova:

- tentação errante: nenhum `q` com `w_b = T(b)·q + O(folga(b))`;
- tentação alinhada: todos esses `q` existem e são gerados, e nenhum é nulo.

> Atualização (01:09 de 18/12): a tentação alinhada foi cortada movendo a ação (seção 24).

## 24. Mover a ação sem Borch [01:09 de 18/12; provado em Lean]

Arquivo `HolmstromProofs/H79R1Move.lean`, sem `sorry`. Notação: `q̃ = q/U'(s)` (o peso
`stableWeight`), `w₂ = f_a' + κ f_a`, `m = mrs·f_a`, e para uma direção `η`:
`ℓ₁ = ∫ η f_a`, `ℓ₂ = ∫ η w₂`, `ℓ₃ = ∫ η m`. `R = ∫ G(x − s)·f_a'` é o ganho marginal do principal
com a ação.

### 24.1. Sinais em `StableProfileSpanned`

`StableProfileSpanned` é definição nossa (seção 21), não da referência. Passou a guardar os
sinais que o certificado produz:

- ramo sem Borch (`ψ₄ > 0` em `lcs_certificate_cases`): `γ₁ = −ψ₁/ψ₄ ≥ 0` e `γ₃ = −ψ₃/ψ₄ ≤ 0`;
- ramo de Borch (`lcs_borch_dominates_or_spanned`): `γ₂ ≥ 0` e `γ₃ = 0`.

A definição ficou mais forte, e a hipótese `hSS` ("todo perfil estável é gerado") também; a
folha só diminui. `lcs_spanned_payoffOnly` passou a concluir `γ₁ ≥ 0 ≥ γ₃` ou `γ₃ = 0`.

### 24.2. A ideia: o caso C sem Borch

O caso C da referência usa uma direção com `ℓ₁ = 0` e `ℓ₂ = 1`. A condição de primeira ordem do
agente se desloca, e a ação sobe. O principal ganha `R·(a' − a) − t·ℓ₃ + o(t)`. Com Borch global
(`mrs ≡ α`), `ℓ₃ = α·ℓ₁ = 0`, e basta `R > 0`. Sem Borch, `ℓ₃` não precisa ser zero, mas o ganho
ainda é positivo se `ℓ₃` for pequeno o bastante.

- Para `θ = ±1`, tome `ℓ₁ = 0` e `ℓ₂ = θ`. Pelos lemas reais da referência
  (`aux_r1_caseC_bump` no ponto de teste `a + θ·t/(4K_q)` e `aux_r1_caseC_loc`), a melhor resposta
  local `a'` satisfaz `a' − a = θ·e` com `e ∈ [t·c, t·B]`, `c = 1/(16 K_q)` e `B = 1 + 3/k`.
- O agente fica pelo menos tão bem quanto antes: `EU_σ(a') ≥ EU_σ(a) = EU_s(a) + t·ℓ₁ = EU_s(a)`.
- O principal ganha pelo menos `t·(min(θRc, θRB) − ℓ₃) + o(t)`, porque `R·θ·e` é linear em
  `e ∈ [tc, tB]`.
- As ações distantes ficam excluídas por `lcs_far_excluded` se `∫ η q̃ < 0`.

`lcm_dominates_move` formaliza isso: existem `c, B > 0` tais que toda direção limitada num
conjunto bom, com exclusão das ações distantes, `ℓ₁ = 0`, `ℓ₂ = θ`, `ℓ₃ < θRc` e `ℓ₃ < θRB`, dá
R1. A prova segue `lc_dominates_caseC'` (`H79R1Cliff.lean`), com o termo `−t·ℓ₃` controlado por
`ell_near` em vez de anulado por Borch.

### 24.3. Alternativa com quatro funcionais

`lcm_direction_or_certificate` aplica `aux_four_alternative` aos pesos `θ·w₂` (`> 0`), `f_a`
(`= 0`), `m − λθ·w₂` (`< 0`) e `q̃` (`< 0`). Sai uma de três coisas:

- **direção**: `S = θ·ℓ₂ > 0`, `ℓ₁ = 0`, `ℓ₃ − λθℓ₂ < 0` e `∫ η q̃ < 0`. Dividindo por `S`:
  `ℓ₂ = θ` e `ℓ₃ < λ`;
- **certificado com `ψ₄ > 0`**: `q̃ = γ₁ f_a + γ₂ w₂ + γ₃ m` com `γ₃ = −ψ₃/ψ₄ ≤ 0` e
  `θγ₂ = (λψ₃ − ψ₁)/ψ₄ ≥ −λγ₃ = λ·|γ₃|`;
- **certificado com `ψ₄ = 0`**: `θ(ψ₁ − λψ₃)·w₂ + ψ₂ f_a + ψ₃ m = 0` q.c. Se `ψ₁ ≠ λψ₃`, o
  escore em `a` é função só de `x` (contradiz `no16`, via `lcs_not_score`). Se `ψ₁ = λψ₃`, então
  `ψ₃ ≠ 0` e `mrs = −ψ₂/ψ₃` q.c.: Borch global.

### 24.4. Unicidade e a faixa do fio da navalha

`lcm_rep_unique`: sem Borch, `f_a`, `w₂` e `m` são linearmente independentes. Um coeficiente de
`w₂` diferente tornaria o escore função de `x` (contra `no16`), e um de `m` diferente daria Borch.
Logo `γ₂` e `γ₃` de qualquer representação são os do perfil.

`lcm_dominates_or_knife` junta tudo, sem Borch:

- subir (`θ = 1`, `λ = min(Rc, RB)`): domina, ou `γ₂ ≥ min(Rc, RB)·|γ₃|`;
- descer (`θ = −1`, `λ = min(−Rc, −RB) = −max(Rc, RB)`): domina, ou `γ₂ ≤ max(Rc, RB)·|γ₃|`.

Isso define `StableProfileKnife` (**definição de caso nova, sinalizada**): Borch global, ou a
representação com os sinais de 24.1 e `γ₂` entre as duas cotas. `lcm_dominates_of_notKnife` é a
versão com as hipóteses da referência.

Leitura: a dominação de primeira ordem falha exatamente quando `q̃` está alinhado com o ganho
líquido do principal. Com a curvatura exata `2k₀` da utilidade do agente em `a` (se `EU_s` for
`C²` em `a`), a ação responde com `a' − a = t·ℓ₂/(2k₀) + o(t)` e a faixa vira o valor único
`γ₂ = R·|γ₃|/(2k₀)`. Com só as cotas quadráticas da referência, a largura da faixa é real: a
resposta pode oscilar entre as cotas. Consequências:

- `γ₃ = 0` força `γ₂ = 0`, isto é, `q̃ = γ₁ f_a`;
- `R = 0` força `γ₂ = 0`.

### 24.5. Novo corte da árvore e checagens

`gap_temptationOutrunsSlack` passou a ser provado por casos. Um perfil estável que não é fio da
navalha fecha por `lcm_dominates_of_notKnife` (aplicado com `hSS q`). Senão, vai para a nova folha
`gap_knifeEdge`, com todas as hipóteses de `gap_temptationOutrunsSlack` mais
`hSK : ∀ q, TemptationProfileStable s a q → StableProfileKnife s a q`.

Corolário novo (proposta alternativa, sem `sorry`): `valuable_of_informative_of_routeFacts_of_notKnife`,
com `RouteE`, `RouteI` e um perfil estável que não é fio da navalha. Contém o corolário
`…_of_stableProfile`, porque um perfil não gerado também não é fio da navalha.

Checagens [verificado]:

- `lake build` passa (8604 jobs). Avisos de `sorry` só na referência e nas três folhas
  (`gap_knifeEdge`, `gap_routeIDegenerate`, `gap_noRouteE`).
- `Checks.lean`: os 5 lemas novos e o corolário usam só `propext`, `Classical.choice` e
  `Quot.sound`. Asserções novas: `gap_temptationOutrunsSlack` usa `lcm_dominates_of_notKnife` e
  `gap_knifeEdge`; os corolários `…_of_stableProfile`, `…_of_slack` e `…_of_notKnife` não
  dependem de `gap_knifeEdge`. As asserções antigas que citavam `gap_temptationOutrunsSlack` como
  folha passaram a citar `gap_knifeEdge`, e todas passam.

### 24.6. O que sobra em `gap_knifeEdge`

- **(i) Tentação errante**: nenhum perfil estável. Nada mudou.
- **(ii) Borch global**: o ramo inteiro continua no resíduo, com `q̃ = γ₁ f_a + γ₂ w₂` e
  `γ₂ ≥ 0`.
- **(iii) Fio da navalha sem Borch**: `q̃ = γ₁ f_a + γ₂ w₂ + γ₃ m` com `γ₁ ≥ 0 ≥ γ₃` e `γ₂` na
  faixa. Inclui o caso `γ₃ = 0`, em que `q̃ = γ₁ f_a` com `γ₁ > 0` (`γ₁ = 0` daria perfil nulo,
  excluído por `lcs_profile_nonzero`).

Análise no papel de (iii) [esboço, nada em Lean]. Sem Borch, a imagem de `η ↦ (ℓ₁, ℓ₂, ℓ₃)` é
`ℝ³`, e `∫ η q̃ = γ₁ℓ₁ + γ₂ℓ₂ + γ₃ℓ₃`. Uma dominação de primeira ordem pede:

- `ℓ₁ ≥ 0` (o agente não perde em `a`);
- `ℓ₃ < R·ℓ₂/(2k₀)` (o principal ganha);
- `γ₁ℓ₁ + γ₂ℓ₂ + γ₃ℓ₃ < 0` (ações distantes excluídas).

Com `γ₂ = R|γ₃|/(2k₀)`, a terceira condição vira `γ₁ℓ₁ < |γ₃|·(ℓ₃ − Rℓ₂/(2k₀))`, cujo lado
direito é negativo pela segunda. Com `γ₁ ≥ 0` e `ℓ₁ ≥ 0`, nenhuma direção serve. O resíduo (iii) é,
portanto, exato para o método de primeira ordem. Fechar pede termos de segunda ordem.

O caso `q̃ = γ₁ f_a` mostra onde está a segunda ordem. Toda direção com `ℓ₁ = 0` tem
`∫ η q̃ = 0`, e o ganho do principal pode ser qualquer um (por exemplo, `ℓ₂ = 0` e `ℓ₃ < 0`:
melhora pura de partilha de risco). O que falha é só a exclusão das ações distantes. A cota de
`lcs_expand` tem um erro `ε·t·T(b)·∫ |η| q̃`, e ele não é pequeno diante de `folga(b)` quando
`T(b)/folga(b) → ∞`.

### 24.7. Próximo passo possível: aversão ao risco ordenada nas ações altas

Ideia [esboço, não verificado em Lean]. Suponha que, nas ações altas, o agente seja **mais avesso
ao risco** que em `a`, no sentido de Arrow–Pratt: `H(·, b) = φ_b ∘ H(·, a)` com `φ_b` côncava e
crescente. A perturbação da referência é feita em utilidade:
`H(σ_t, a) = H(s, a) + t·η`. Pela concavidade de `φ_b`,

`H(σ_t, b) − H(s, b) ≤ φ_b'(H(s, a))·t·η = (H_w(s, b)/H_w(s, a))·t·η`,

sem o erro `ε`. Integrando contra `f_b`, o ganho da ação `b` fica no máximo
`t·T(b)·∫ η q̃ + t·∫ η r_b/U'(s)`. Então `∫ η q̃ ≤ 0`, e não só `< 0`, já basta para excluir as
ações distantes. Consequências:

- o caso `q̃ = γ₁ f_a` fecharia com uma direção de `ℓ₁ = 0` e `ℓ₃ < 0`;
- no fio da navalha, só sobraria a fronteira da faixa.

A condição vale com igualdade quando `H` é multiplicativamente separável,
`H(w, b) = g(b)·U(w) − V(b)`. Nesse caso o ganho é exatamente linear em `t`.

### 24.8. Leitura de KKT do fio da navalha [hipótese, só no papel]

Seja `μ := R/(2k₀)`, com `2k₀` a curvatura da utilidade do agente em `a`. Em primeira ordem, uma
direção `η` domina se:

- `ℓ₁ ≥ 0`: restrição de participação, pois o agente não pode perder;
- `∫ η q̃ ≤ 0`: restrição "no infinito". Quando `T(b)/folga(b) → ∞`, qualquer `∫ η q̃ > 0`
  torna alguma ação alta melhor resposta, para todo `t > 0`;
- `μ·ℓ₂ − ℓ₃ > 0`: o principal ganha. A ação anda `t·ℓ₂/(2k₀)`, o que vale `R·ℓ₂/(2k₀)`, e a
  partilha de risco custa `ℓ₃`.

Pelo lema de Farkas, o sistema não tem solução se e só se existem `λ, ν ≥ 0` com

`ν·q̃ = λ·f_a + μ·(f_a' + κ f_a) − mrs·f_a` (q.c.).

- **Caso `ν = 0`.** Fica `μ·f_a' = (mrs − λ − μκ)·f_a`. Com `R ≠ 0`, o escore é função de `x`,
  o que contradiz `no16`. Com `R = 0`, sobra `mrs ≡ λ`, isto é, Borch.
- **Caso `ν > 0`.** Fica `q̃ = γ₁ f_a + γ₂ w₂ + γ₃ m` com `γ₁ = λ/ν ≥ 0`, `γ₂ = μ/ν`,
  `γ₃ = −1/ν < 0`. Logo `γ₂ = R·|γ₃|/(2k₀)`. **É exatamente o fio da navalha (iii) com
  `γ₃ < 0`.**

Reescrito, o fio da navalha diz:

`mrs(x) = λ + μ·(f_a'/f_a + κ(x)) − ν·q̃/f_a`.

É a condição de Holmström com um termo a mais, o da restrição ativa contra ações arbitrariamente
altas. Como `mrs` só depende de `x`, esse termo cancela a dependência em `y` do escore:
`q̃/f_a = (μ/ν)·f_a'/f_a + função de x`.

Consequências:

1. **O resíduo (iii) não é artefato técnico.** É o conjunto em que o contrato `s(x)` satisfaz as
   condições de primeira ordem do problema com `(x, y)`. Ali, `y` tem valor marginal zero em
   primeira ordem. Fora dele (formalmente, fora da faixa), mover a ação fecha, e isso está
   provado.
2. **Candidato a contraexemplo de R1 na versão formal.** Suponha um modelo do resíduo em que:
   - o problema relaxado (em utilidade em `a`) seja côncavo: `G` côncava e `H(·, a)⁻¹`
     convexa dão objetivo côncavo, e as restrições são lineares;
   - a abordagem de primeira ordem valha, com a restrição no infinito.

   Então `s` seria ótimo também entre os contratos em `(x, y)`, e o sinal `y` não teria valor.
   **Não verificado:** nenhum modelo foi construído. Falta checar se um modelo de penhasco (seção
   7) realiza `q̃` com essa dependência exata em `y` e satisfaz `IsSecondBest`, as cotas
   quadráticas, `F_a ≤ 0` e o resto das hipóteses.
3. **Relação com a seção 20.4, item 2.** Ali o candidato era `μ = 0` (`ψ₂ = 0`), e a pergunta era
   se `R ≠ 0` fecharia movendo a ação. A resposta é não em geral: com `R ≠ 0`, o multiplicador
   `μ = R/(2k₀)` é absorvido pela dependência de `q̃` em `y`, e o caso só fecha fora da faixa.
4. **As duas folgas entre o resíduo formal e o conjunto de KKT.**
   - A faixa `[min, max]` no lugar do valor `R|γ₃|/(2k₀)`. Vem das cotas quadráticas da
     referência e sumiria com `EU_s` de classe `C²` em `a`.
   - A desigualdade estrita `∫ η q̃ < 0` no lugar de `≤ 0`. Vem do erro `ε` da expansão e
     sumiria com a ordem de Arrow–Pratt da seção 24.7.

   Com as duas, o resíduo de primeira ordem seria exatamente o conjunto de KKT com `ν > 0`, mais
   a tentação errante.

## 25. Um modelo do fio da navalha e as hipóteses da referência [05:27 de 18/12; papel + numérico]

Outro modelo (Neon) respondeu a um pedido de contraexemplo para o resíduo da seção 24.8. O pedido
resumia as hipóteses e **omitia duas**: `MarginalDisutilityPos` (`H_b(w, b) < 0` para todo `w ∈ ℝ`
e todo `b ∈ A`) e `InFootnote21Class`. A resposta é correta para o enunciado que recebeu, mas não
para a referência.

### 25.1. O modelo

- `A = ℝ`, `a = 0`. Estados `(0,0), (0,1), (M,0), (M,1)` com `M = 8005` e `ν` de contagem.
- `f₀ = (1/4, 1/4, 1/4, 1/4)`, `f_a = (−3/16, −1/16, 1/16, 3/16)` e
  `f_∞ = (1/12, 3/12, 3/12, 5/12)`.
- `f(·, b) = (1 − ψ(b))·(f₀ + φ(b)·f_a) + ψ(b)·f_∞`. Aqui `φ(b) = b` em `[−1/2, 1/2]` com
  `|φ| ≤ 3/4`, e `ψ` vale `0` para `b ≤ 1` e `1` para `b ≥ 2`.
- `G(z) = z`. Piso `c = 1`, `u(w) = 2√w` e custo em utilidade `C(v) = v²/4`.
- `α(b) = 1` para `b ≤ 2` e `α(b) = 1 + e^{−1/(b−2)}·(b−2)⁴` para `b > 2`.
- `H(w, b) = α(b)·u(w) − V(b)`, com `V(b) = α(b)·Σ v₀ f(·, b) − (5 − 500 b²)`.
- O contrato é `s(0) = 4` e `s(M) = 9` (`v₀ = 4, 6`), logo `EU_s(b) = 5 − 500 b²` em todo `b`.
- Na seção 24.8: `R = 2000`, `μ = R/(2k₀) = 2`, `λ = 4`, `ν = 3/2` e `q̃ = f_∞`. A identidade
  `ν q̃ = (λ − mrs) f₀ + μ f_a` vale estado a estado.

### 25.2. O que foi conferido

- **Identidade de KKT e números:** os quatro estados, `R` e `EU_s(0) = 5` foram recalculados.
- **Prova global de otimalidade de Pareto**, passo a passo, à mão:
  - passo 1: restrição no infinito `Σ Δv f_∞ ≤ 0`, porque `n²/α(n) → 0`;
  - passo 2: `â > 2` é inviável;
  - passo 3: `|â| ≥ 1/2` com `â ≤ 2` perde por Jensen (`8005 − 129²/4 < 3996`);
  - passo 4: `|â| < 1/2`, pela condição de primeira ordem do agente, pela identidade de KKT e por
    Cauchy–Schwarz. Resulta `EP(σ, â) − EP(s, 0) ≤ −0,0386·‖Δv‖²`.
- **Script do Neon, rodado aqui:**
  - sem a cauda, `y` dá ganho de cerca de `0,499`;
  - com restrição de incentivo numa ação finita `b_max`, o ganho cai: `0,30` em `50` e `0,019`
    em `200`;
  - com a restrição no infinito, o ganho máximo é `0` em 300 pontos de partida.

### 25.3. Hipóteses da referência que o modelo viola

1. **`MarginalDisutilityPos`, para `b < 0`.** Com `α = 1`, `H_b = −V'(b) = −(φ'(b)/2 + 1000 b)`.
   Isso é positivo para `b < −1/2000`.
   - **Diagnóstico:** com `H` decrescente em `b`, a folga das ações baixas é limitada pelo ganho
     de produto: `S(b) < m(0) − m(b) ≤ max v₀ − min v₀`, com `m(b) := Σ v₀ f(·, b)`.
   - **Conserto plausível:** folga pequena abaixo de `a`. Mas o passo 3 da prova tem de ser
     refeito para `â < 0`. Não verificado.
2. **`MarginalDisutilityPos`, para `b > 2`.** `H_b = α'(b)·(u(w) − 16/3) − 1000 b > 0` para `w`
   e `b` grandes. O Neon apontou isso.
   - **Não tem conserto nesta família** (seção 25.4).
3. **`InFootnote21Class`.** Em `b ≥ 2`, `f = f_∞` não depende de `b`, `f_a = 0`, e (16) vale.
   Em `a = 0` ela falha.
   - **Conserto:** `1 − ψ = ε(b) > 0` e `φ` estritamente crescente.
   - **Por que o passo 2 sobrevive:** um contrato que melhora o principal tem `Δv` limitado.
     `Σ (v²/4) f_â ≤ M − 3996` e `f ≥ 1/12` dão `v ≲ 440`. Basta `α ε·440 < S`.
   - Não verificado em detalhe.
4. **`AgentRiskAverse`.** Pede `H(·, b)` de classe `C²`, estritamente côncava em todo `ℝ`. `2√w` só
   está definida para `w ≥ 0`.
   - **Conserto simples:** estender abaixo de `c`, onde nenhum contrato da classe vai.
5. **Passam:** `Density`, `FaNonpos` (se `φ` for crescente com `φ ≤ 2/3` em `(1, 2)`),
   `DerivsWellDefined`, `PrincipalConcave`, `PrincipalMarginalUtilityPos`, `IsSecondBest` (com
   `H̄ = 5`), `StrictlyInsideBand` (com `d > 4`), `hsep`, as cotas quadráticas, `hreg`, `hzf`,
   `IsInformative` e `hunique`.

### 25.4. Lema (papel): na família multiplicativa, `MarginalDisutilityPos` impede o mecanismo

Seja `H(w, b) = α(b)·u(w) − V(b)`, com `u` estritamente côncava em `ℝ`, `u'(s) > 0` e finitos
resultados. Escreva `m(b) := Σ u(s) f(·, b) ≤ max u(s)`, `S(b) := EU_s(a) − EU_s(b)` e
`Ū := sup u > max u(s)`.

1. **Sinal de `α'`.** `u` é ilimitada abaixo. Então `H_b < 0` com `w → −∞` força `α' ≥ 0`.
2. **Uma desigualdade diferencial.** `V = α m − EU_s(a) + S`. Com `w → +∞`, `H_b < 0` dá
   `α'(Ū − m) − α m' ≤ S'`, isto é, `(α (Ū − m))' ≤ S'`.
3. **Integrando**, `α(b) ≤ (S(b) + C)/(Ū − max u(s))`.
4. **Conclusão.** A tentação `α(b)·Σ u'(s) f_b` é `O(S(b) + C)`, e a razão tentação/folga fica
   limitada (a folga é `≥ δ₀`). Se `Ū = +∞`, já `α' ≡ 0` em toda parte.

Logo o mecanismo do Neon (tentação que cresce por um fator multiplicativo `α(b) → ∞`) **não
existe** sob a referência. Com resultados contínuos e `u` muito côncava (`u'(w)/(Ū − u(w))`
ilimitada), o passo 3 pode falhar: em aberto.

### 25.5. O que sobra: `H` geral, íngreme em salário baixo

`MarginalDisutilityPos` não limita `H_w(s, b)` em salários baixos. Com `H(·, b)` muito inclinada
em `s(0) = 4` e despencando abaixo de `4`, a tentação pode crescer mais que a folga. Isso fica
concentrado nos estados de `x` baixo, porque a concavidade limita `H_w(9, b)` pela folga.

Então `q̃` se anula nos estados de `x` alto, e o KKT pede `score(x, y)` constante em `y` nesses
estados. `y` precisa ser informativo só nos estados de `x` baixo, o que basta para
`IsInformative`.

Construir esse modelo e refazer a prova global é a próxima pergunta. A restrição no infinito agora
vem de uma `H` não linear em `w`, e a prova não é mais a do passo 1.

## 26. Distribuições distantes pouco atraentes [05:47 de 18/12; provado em Lean]

### 26.1. A ideia: trocar a derivada por uma ação fixa

Todas as exclusões das ações distantes até aqui eram de primeira ordem: o ganho de `b` sob a
perturbação era controlado por `∂H/∂w (s, b)`, e o resíduo é justamente onde essa derivada cresce
mais que a folga. A seção 25.5 mostrou que isso é possível com `MarginalDisutilityPos`: basta `H(·, b)`
ficar íngreme em salários baixos.

Mas o ganho **real** de uma perturbação de tamanho `t` não é o de primeira ordem. Com
`MarginalDisutilityPos`, `H(w, b) ≤ H(w, B)` para todo `w` e todo `b ≥ B`. Logo, para **qualquer**
contrato `σ`:

`EU_σ(b) = ∫ H(σ, b)·f_b ≤ ∫ H(σ, B)·f_b`.

O lado direito usa uma só função `H(·, B)`. No conjunto bom o salário fica numa faixa compacta,
onde `H(·, B)` tem um único Lipschitz `L`. Então `∫ H(σ_t, B)·f_b ≤ ∫ H(s, B)·f_b + K·|t|·C·L`,
uniformemente em `b`.

### 26.2. O corte

`FarDistributionUnattractive` (sinalizada): há `B ≥ a` e `κ > 0` com
`∫ H(s, B)·f_b ≤ EU_s(a) − κ` para todo `b ≥ B`.

- **Ações `b ≥ B`:** `EU_σ(b) ≤ EU_s(a) − κ + K C L |t| < EU_s(a) − C|t| ≤ EU_σ(a)` para `t`
  pequeno.
- **Ações em `[a + ρ, B]`:** compacto. `∂H/∂w` é limitada em (faixa de salários) × `[a, B]`
  (`aux_r1_deriv_bounded` da referência). O ganho é `O(|t|)`, contra a folga `δ₀`.
- **Ações abaixo de `a`:** `far_below` da referência.

Isso exclui as ações distantes em **toda** direção limitada num conjunto bom. A tricotomia da
referência (casos A e C) fecha R1 (`lcd_dominates`). O corte não usa nada do fio da navalha: vale
sozinho, com as rotas. Também não pede payoff limitado nem `s` limitado.

**Relação com o teto de pagamento.** `PayCeilingUnattractive` (seção 11) pede `H(w, B) < EU_s(a)`
para todo pagamento `w` até um teto de `s`. No papel, isso implica `FarDistributionUnattractive`: a
média sob `f_b` fica abaixo do máximo de `H(·, B)` no compacto `[c, teto]`. Não formalizado; falta,
por exemplo, a mensurabilidade de `H(s, B)·f_b`. A versão nova só olha a média.

### 26.3. O que sobra: `gap_farDistributionAttractive`

Para todo `B ≥ a` e todo `κ > 0`, alguma ação `b ≥ B` tem `∫ H(s, B)·f_b > EU_s(a) − κ`.

Leitura: as distribuições das ações muito altas são boas para o agente quando avaliadas com o custo
de qualquer ação fixa. Mas, avaliadas com o próprio custo, ficam pelo menos `δ₀` abaixo:
`∫ [H(s, B) − H(s, b)]·f_b ≥ δ₀ − κ`.

Num contraexemplo, portanto:

1. a produção melhora sem limite nas ações altas (`f_b` desloca massa para resultados cujo
   pagamento `s` vale muito sob `H(·, B)`);
2. o custo `H(·, B) − H(·, b)` cresce o bastante para compensar, nos resultados que `f_b`
   carrega;
3. e, pela seção 25.5, `H(·, b)` precisa ficar íngreme em algum salário de `s` (senão a tentação é
   limitada pela folga e a seção 22 fecha).

No modelo do Neon (seção 25), o item 1 valia com `α(b) → ∞`, mas à custa de violar
`MarginalDisutilityPos`. Com a hipótese, o item 2 obriga o custo a crescer nos salários de `s`. A
pergunta é se isso é compatível com o item 3 e com a otimalidade de `s`.

## 27. O limite `H_∞`, a literatura e o fio da navalha local [07:28 de 18/12; numérico]

Segunda resposta do Neon, à pergunta da seção 26. Aqui avalio a resposta, a ligo à literatura e
testo numericamente o fio da navalha que ela propõe.

### 27.1. A dicotomia `H_∞`: quase toda já está na árvore

Com `MarginalDisutilityPos`, o limite `H_∞(w) = lim_{b → sup A} H(w, b)` existe em `[−∞, ∞)`. Ele
é côncavo e semicontínuo superiormente (é um ínfimo de funções contínuas).

- **(A)** `H_∞` é finito em algum `w₀ < c`. Então `H_w(·, b)` é limitada em `[c, ∞)`, de forma
  uniforme em `b ≥ a`. Isso já está coberto por `CliffAtOrBelowMinPay` (cortado na seção 6), e o
  resíduo tem `hcl : ¬ CliffAtOrBelowMinPay`.
- **(B)** `s` é limitado e `H_∞` é finito no ínfimo essencial `ℓ` de `s`. Então `H_∞` é contínua em
  `[ℓ, sup s]`: é semicontínua superiormente, e a concavidade com valores finitos nas pontas dá a
  semicontinuidade inferior. Por Dini, `H(·, b) ↓ H_∞` uniformemente, e isso dá
  `FarDistributionUnattractive`.
  - O caso "estritamente acima do penhasco" já está em `SafeInformativeBand` com `S` igual ao
    espaço todo. (B) só acrescenta a borda `ℓ` igual ao penhasco com `H_∞(ℓ)` finito.
  - Não formalizado: rende pouco.

**Consequência (no papel):** no resíduo, ou `s` é ilimitado, ou `H_∞(ess inf s) = −∞`. Em outras
palavras, o pagamento de `s` encosta no penhasco.

### 27.2. A literatura: Chaigneau, Edmans e Gottlieb (2019)

Referência: "The informativeness principle without the first-order approach", *Games and Economic
Behavior* 113, pp. 743–755.

**O que o artigo mostra** (ações finitas; utilidade `G(e) + K(e)V(w)`):

- Sem a abordagem de primeira ordem, um sinal informativo pode ter valor zero.
- Isso só ocorre quando vários ICs estão ativos com o **mesmo preço-sombra** (o Exemplo 3 deles).
  - Transferir pagamento para os estados de razão de verossimilhança alta relaxa um IC.
  - A mesma transferência aperta o outro IC na mesma medida.
- O Teorema 1 deles diz que isso não é genérico: fora de um conjunto de medida nula, um sinal
  globalmente informativo tem valor.

**Leitura para a referência:**

- `AgentChoiceWellSeparated` (folga `δ₀`) deixa folgados os ICs das ações distantes atingidas.
- O único segundo IC ativo possível é o "**no infinito**": o supremo, não atingido, das ações
  distantes sob contratos perturbados.
- O resíduo da árvore é exatamente esse caso: o fio da navalha (seção 24.8) é o KKT com esse IC.
- **Conjectura:** R1, como está formalizado, é falso, mas só de forma não genérica.

### 27.3. Duas paredes não bastam: a cota de primeira ordem é frouxa

**O modelo.** Tome o penhasco do Neon:

- `Φ(w, b) = ∫₀^b γ ln(1 + e^{−(w − w₀)/ε(t)}) dt`, com `ε(t) = e^{−t}`;
- `s = w₀` em `x = 0`;
- massa de penhasco nas **duas** células: `q(b) ~ K₀/(b ln 2)` em `(0,0)` e `p(b) ~ K₁/(b ln 2)` em
  `(0,1)`, com `K₀, K₁ > 0`.

**A perturbação.** Suba `σ(0,1)` em `Δ` e baixe `σ(0,0)` em `Δ` (é o espalhamento de Holmström). Seja
`L = ln(1/Δ)` e `z = b − L`.

- O ganho da célula `(0,1)` satura em `≈ K₁ z/b`.
- A perda da célula `(0,0)` cresce como `≈ K₀ e^z/(b ln 2)`.
- O ganho líquido nas ações distantes fica `≤ C/L → 0`.

A cota tangente `t·∫η H_w(s, b) f_b` explode nesse modelo, mas o ganho verdadeiro some quando
`Δ → 0`. Como `δ₀` é fixo, a exclusão das ações distantes vale, e R1 sai pelo argumento da própria
referência.

**Consequência:** um contraexemplo exige que a célula parceira quase não tenha massa de penhasco, isto
é, `q(b)·[Φ(w₀ − r, b) − Φ(w₀, b)] → 0`. É o desenho do Neon, com `q(b) ~ e^{−2b}`. Então só a
célula `(0,1)` tem parede (`σ(0,1) ≤ w₀`), e `(0,0)` fica livre nos dois sentidos.

**A árvore e o resíduo.** Os cortes da árvore são de primeira ordem e não veem o modelo de duas
paredes. Isso não muda o resíduo: a árvore só garante suficiência.

**Ressalva (18/12, 07:55).** A conta acima vale só para a forma do Neon (`γ ≡ 1`, `ε(t) = e^{−t}`, massa
`~ 1/b`). Ela não é um teorema sobre penhascos em geral:

- com `γ(t) = g e^t` e `ε(t) = e^{−λt}` (a forma usada na seção 28), o ganho da célula `(0,1)`
  satura depressa e a neutralização pela célula `(0,0)` deixa de valer;
- baixar `σ(0,0)` de um `D` **fixo** (não infinitesimal) pode dissuadir as ações distantes quando
  `λ > β`.

A conclusão "um contraexemplo precisa de uma só parede" fica como heurística do modelo do Neon. A seção
28 usa uma só parede por outro motivo: a massa de `(0,0)` some em ordem superexponencial
(`r(b) ~ e^{−βb − c₃b³}`).

### 27.4. O fio da navalha local existe (numérico)

**O modelo reduzido** (`notas/h79r1_knife_local.py`):

- células `(0,0)`, `(0,1)` e `X`;
- `u(w) = −e^{−w}`, `H = u(w) − V(b)` perto de `a = 0`, principal neutro ao risco;
- `P₀(b)` logística, `V(b) = κ b + m b²/2`;
- a divisão de `P₀` entre as células `y` tem inclinação `β` em `a`;
- parede `v₀₁ ≤ v̄`.

**O que é testado:**

- **No mundo só-x,** `v₀ = v̄` fixa a ação. A parede está ativa quando o valor cai se `v₀` sai dela.
- **No mundo com `y`,** sobra uma família de dimensão 1 (`v₀₀`, `v_X`, `a'`). `β` é ajustado para
  `Π_y'(0) = 0` (o fio da navalha), e verifica-se `Π_y''(0) < 0`.
- **A grade** cobre `a' ∈ [−0,3; 0,3]` e `d ∈ [0; 0,3]` (com `v₀₁ = v̄ − d`). O máximo de
  `Π_y(a', d)` deve cair em `(0, 0)`.

| `v̄` | `m` | `β` | `ℓ₀₀` | `ℓ₀₁` | inclinação da parede | `Π_y''(0)` | máximo da grade em |
|---|---|---|---|---|---|---|---|
| −1,5 | 3 | 1,443 | −1,222 | 0,222 | 0,051 | −12,7 | `(0, 0)` |
| −1,2 | 1 | 0,090 | −0,545 | −0,455 | 0,010 | −6,5 | `(0, 0)` |
| −1,0 | 1 | 1,581 | −1,291 | 0,291 | 0,148 | −4,2 | `(0, 0)` |
| −0,8 | 0,5 | 1,826 | −1,413 | 0,413 | 0,301 | −2,1 | `(0, 0)` |

Nos quatro casos, a parede está na célula de razão de verossimilhança maior (`ℓ₀₁ > ℓ₀₀`). Lá o
principal gostaria de pagar mais e não pode. Dentro do problema relaxado (participação, condição de
primeira ordem, parede), **o contrato só-x continua ótimo com `y`: `y` tem valor local zero.**

### 27.5. O que falta para um contraexemplo completo

1. **Otimalidade global**, nos dois mundos, sobre todos os `(σ, a')`. Isso inclui:
   - a região R2, que fura a parede: sobe `σ(0,1)` acima de `w₀` e baixa `σ(X)` até
     `H_∞(σ(X)) ≤ EU_σ(a')`;
   - as ações intermediárias.
2. **As hipóteses técnicas da referência num modelo completo:**
   - `H_b < 0` em todo `w`, `H` de classe C² e côncava em todo ℝ;
   - `FaNonpos` e a classe da nota 21 em toda ação;
   - `σ ∈ [c, d + x]` e o crescimento quadrático;
   - a folga no infinito: `H_∞(s_X) − K₁ ≤ EU_s(a) − δ₀`;
   - a parede de verdade: `H_∞(s_X) > EU_s(a)`, o que também derruba `FarDistributionUnattractive`.
3. **A formalização em Lean.** `IsSecondBest` é uma otimalidade global, e esta é a parte cara.

### 27.6. Balanço

O resíduo `gap_farDistributionAttractive` é, no papel, o caso de Chaigneau, Edmans e Gottlieb com um
IC no infinito.

- Há forte indício de que ele não é vazio: o fio da navalha local existe.
- Se o modelo completo fechar, R1 como está formalizado é falso, mas só de forma não genérica.
- As versões corretas são as que a árvore já prova sem `sorry`. Por exemplo, R1 vale com
  `FarDistributionUnattractive` (`valuable_of_informative_of_routeFacts_of_farDist`) ou com a
  tentação limitada pela folga.

## 28. O teste global do fio da navalha: a fuga `R_y` [08:06 de 18/12; numérico]

Nada desta seção está em Lean. Os números vêm de grades e de programas convexos; não são provas.

### 28.1. Três resultados: o fio local fecha, o global não

**O modelo** (`notas/h79r1_knife3.py`):

- resultados `x = 0` (células `(0,0)` e `(0,1)`, separadas por `y`), `x₁ = 0,1` (produto baixo) e `M`;
- `P₀(b) = (1 − θ)/(1 + e^{b})`, `P_M(b) = θ/(1 + e^{−k_S(b + c_M)})`, `P₁ = 1 − P₀ − P_M`: as ações
  distantes levam a massa de `0` para `x₁`, então rendem pouco produto;
- `r(b) = q/P₀ = 1/(1 + ((1 − r₀)/r₀) e^{βb + c₃b³})`, decrescente;
- `H = u(w) − V(b) − Φ(w, b)`, com `u = −e^{−w}`, `V' = A/cosh((b − μ)/τ)` e
  `Φ(w, b) = g ∫₀^b χ(t) e^t ln(1 + e^{−(w − w₀)e^{λt}}) dt` (penhasco em `w₀ = u⁻¹(v̄)`, ligado a partir de
  `t₀ = 1`).

A massa de `(0,0)` some em ordem `e^{−βb − c₃b³}`. Por isso só a célula `(0,1)` tem parede: com
`σ(0,1) ≤ w₀` o penhasco dissuade as ações distantes; com `σ(0,1) > w₀` o limite delas é
`L = (1 − θ) H_∞(σ(x₁)) + θ H_∞(σ(M))`, que não depende do pagamento no resultado `0`.

**A calibração** (`kL = 1`, `θ = 0,25`, `c_M = 0,6`, `M = 6`, `v̄ = −1,5`, `A = 0,25`; o resto no padrão do
script). O deslocamento `sh` põe o ótimo só-x na parede em `a = 0`.

| teste | resultado |
|---|---|
| fio local | `β = 0,316`; `ℓ₀₀ = −0,646 < ℓ₀₁ = −0,330`; maior autovalor da Hessiana em `(a', v₀₀)`: `−0,767`; inclinação da parede `0,095` |
| incumbente `(s, 0)` | `s₀ = w₀ = −0,4055`, `s₁ = 0,713`, `s_M = 0,816`; folga `0,0089` para `|b| ≥ 0,3`; com `σ(0,1) = w₀ + 10⁻⁶` a ação distante paga `0,050` a mais que `a = 0` (a parede é de verdade) |
| só-x, força bruta (41 e 81 pontos por salário) | nada supera `Π* = 1,08397` (o excesso `2·10⁻⁴` da grade de 81 é artefato: o contrato achado tem `s₀ = w₀` e `a' = 0,01`, ponto da grade de ações) |
| só-x, programas convexos | `W_x = Π*`; `R_x = Π* − 2,75·10⁻⁴` |
| mundo `y`, força bruta (41 pontos) | `+0,0218` em `(s₀₀, s₀₁, s₁, s_M, a') = (−0,60; 0,05; 0,57; 0,70; −0,02)` |
| mundo `y`, programas convexos | `W_y = Π*` (o fio vale também no global de `W_y`); `R_y = Π* + 0,025` em `a' = 0` |
| mundo `y`, família de primeira ordem densa | `1,1088`, globalmente IC na grade de ações |

**Conclusão:** nessa calibração `(s, 0)` é, numericamente, o segundo melhor só-x, mas `y` melhora
estritamente. **Não é contraexemplo.** A melhora abandona a parede: `σ(0,1) > w₀`, e as ações
distantes são contidas baixando `σ(x₁)` e `σ(M)`.

### 28.2. Por que `R_y` escapa

Sejam `W` a região da parede (`σ(0,1) ≤ w₀`) e `R` a região sem penhasco em que as ações distantes
são contidas pela restrição `L ≤ EU_σ(a')`.

1. **`L` não vê o resultado `0`.** No infinito `P₀ → 0`, e a parede só liga `L` a `σ(0,1)`. Logo, em `R`,
   o pagamento no resultado `0` é livre diante de `L`.
2. **No mundo só-x,** o incentivo local vem do espalhamento entre `0` e os outros resultados. Com
   participação na igualdade, `L − EU(a') = P₀(ũ − ū₀) − ΔV`, em que `ΔV = V_∞ − V(a')`, `ū₀` é a utilidade
   em `0` e `ũ` é a média de `u(σ(x₁))` e `u(σ(M))` com pesos `((1 − θ) − P₁, θ − P_M)/P₀`. O mesmo
   espalhamento que dá incentivo aumenta `L`.
3. **No mundo `y`,** a divisão `y` dentro do resultado `0` dá incentivo sem mexer em `ū₀`, logo sem
   mexer em `L`. A restrição distante fica barata.
4. **Um segundo instrumento invisível:** a divisão entre `x₁` e `M`. As proporções do deslocamento
   marginal em `a = 0` são `(P₁', P_M') ≈ (0,10; 0,09)`; as do deslocamento até o infinito são
   `(α₁, α_M) ≈ (0,35; 0,025)`. Com proporções diferentes, `R_x` também ganha um instrumento, e por isso
   `R_x` fica a `3·10⁻⁴` de `Π*`.

**A identidade do fio (KKT).** No fio, as condições de Kuhn–Tucker dos dois mundos coincidem. Com `ω`
o multiplicador da parede só-x, `μ` o do IC local e `p = (1 − r)P₀`:

`β = ℓ₀₁ − ℓ₀₀ = ω/(μ p)`.

`β` pequeno pede parede quase solta (`ω` pequeno).

### 28.3. O que um contraexemplo precisaria nessa família

1. **Proporções alinhadas** entre o deslocamento marginal e o deslocamento até o infinito. Isso
   equivale a dois resultados `{0, X}`, e então as ações distantes são produtivas.
2. **`R_x` inviável perto do ótimo relaxado.** Com dois resultados, `R_x` é viável em `a'` se e só se
   `V'(a')/(V_∞ − V(a')) ≤ |P₀'/P₀|(a')`, independentemente do nível dos salários.
3. **`β` pequeno no fio.** Em `R_y` a divisão `y` tem de dar o resto `Res = V' − |ℓ₀| ΔV` do incentivo,
   com `u₀₁ − u₀₀ ≥ Res/(P₀ r(1 − r) β)`. Com `β` pequeno a divisão é cara (e `u < 0` limita a divisão).
4. **Ações altas caras.** Com `V` plano depois do bico (o que deixa as ações distantes atraentes), as
   ações logo antes do penhasco ficam baratas de implementar e, com dois resultados, produtivas. É a
   tensão que derrubou as calibrações da seção 27 e a primeira tentativa de dois resultados.

O teste com dois resultados está em `notas/h79r1_knife2o.py`.

### 28.4. Dois resultados: o que a estrutura força [08:50 de 18/12; papel + numérico]

**O modelo** (`notas/h79r1_knife2o.py`):

- `P₀(b) = L(k_L(b + sh))`, com `L` a logística decrescente;
- `r(b)` como antes, com `c₃` pequeno (`c₃ = 1` deixa `y` muito informativo longe de `a = 0`, e `W_y`
  ganha em `a' ≈ 0,78`; com `c₃ = 0,02` isso some);
- `V'` sobe em torno de `0`, fica num platô até `b_hi` e cai (`vshape = 2`);
- com `k_L ≤ 1`, `P₀(b) Φ(w₀, b)` não vai a zero, e a parede em `(0,1)` dissuade de verdade;
- `H̄` é escolhido para que o contrato só-x na parede implemente `a = 0`.

**Fatos de papel (dois resultados, `a' < t₀`):**

1. **Só-x prende a ação.** Com `u₀` e `u_X` fixados pela participação e pela condição de primeira ordem,
   `u₀ = φ(a') = H̄ + V(a') − P_X(a') s(a')`, com `s = V'/|P₀'|`.
2. **A segunda ordem escolhe o lado da parede.** `s'(0) = −EU''(0)/|P₀'(0)|`. Logo `EU''(0) < 0` força
   `s'(0) > 0` e `φ'(0) = −P_X s'(0) < 0`. A parede (`u₀ ≤ v̄`) impede o principal de implementar uma
   ação **menor**: o ótimo relaxado está em `a_r < 0`.
3. **`R_x` tem forma fechada.** `R_x` é viável em `a'` se e só se `V'(a')/(V_∞ − V(a')) ≤ |P₀'/P₀|(a')`
   (sem `Φ_∞`); o nível dos salários não importa.
4. **A fuga distante do mundo `y`.** `q = rP₀` some mais depressa que `P₀`. Com `σ(0,0)` baixo, a célula
   `(0,0)` vira um sinal quase perfeito de "não longe": o principal implementa uma ação distante
   `b* ≈ 18` quase pelo custo de primeiro-melhor. No só-x isso é impossível, porque `P₀` decai só
   exponencialmente e o supremo não é atingido.
5. **Para bloquear a fuga 4,** o valor de primeiro-melhor das ações distantes tem de ficar abaixo de
   `Π*`. Com a parede real (`s_X > w_far`, em que `u(w_far) − V_∞ − Φ_∞(w_far) = H̄`), isso exige
   `X < (w_far − w₀) − (P_X/P₀)(s_X − w_far)`: o produto tem de ser menor que o espalhamento salarial.

**O melhor candidato até aqui:**

- calibração: `k_L = 0,5`, `κ = 0,7`, `X = 1`, `A = 0,08`, `v̄ = −1,3`, `b_hi = 1,2`, `t₀ = 0,8`,
  `c₃ = 0,02`;
- fio: `β = 0,029`, Hessiana negativa, folga `0,0012`, margem distante `+0,18`;
- primeira ordem: `W_y = Π*` só em `a' = 0`; `R_x = Π* − 0,037`; `R_y = Π* − 0,026`;
- **força bruta global:** o só-x fecha, mas `y` ganha `+0,33` pela fuga 4 (`b* ≈ 18`, salários
  `(−1,5; 0,25; 0,25)`).

Nas varreduras, nenhuma calibração no fio bloqueia a fuga 4 com a parede real. A seção 28.5 mostra
por quê, e a 28.6 mostra a saída: o piso salarial `c`.

### 28.5. O fio força `X > s_X − w₀`, e então a fuga distante vence sem piso [08:50 de 18/12; papel]

**A conta.** Na família da parede (`u₀₁ = v̄`, participação e condição de primeira ordem ativas),
derive o valor em `a' = 0`. Com `c(v) = −ln(−v)` (o salário que entrega a utilidade `v`):

- `Π_y'(0) = A₀ − B·θ`, em que:
  - `A₀ = P_X'(0)·(X − (s_X − w₀))` é o ganho de subir a ação com os salários fixos;
  - `B = P₀ P_X K D / P₀' > 0`, com `K = −EU''(0) > 0` (segunda ordem do agente) e
    `D = c'(v̄) − c'(u_X) < 0` (`c` convexa e `v̄ < u_X`);
  - `θ = P₀' / (P₀' + ρ P₀ P_X)`, com `ρ = (ln r)'(0) = −β(1 − r₀)`. Para `β > 0`, `θ ∈ (0, 1)`.
- O só-x é o caso `θ = 1`: `Π_r'(0) = A₀ − B`.

**Fato 1 (o fio).** O fio é `A₀ = B·θ > 0`. Logo `X > s_X − w₀`: o produto excede o espalhamento
salarial do contrato vigente.

**Fato 2 (duas paredes não têm fio).** Se a célula `(0,0)` também fosse parede, a família com
`u₀₀ = v̄` teria `θ₀` com `ρ₁ = (ln(1 − r))'(0)` no lugar de `ρ`. As duas inclinações nulas pedem
`ρ = ρ₁`, isto é, `r'(0) = 0`: `β = 0`, e `y` não informa nada em `a`.

**Fato 3 (a fuga vence sem piso).** A parede real dá `s_X > w_far`. O primeiro-melhor distante vale
`X − w_far`, e:

- `Far − Π* = P₀ (X − (w_far − w₀)) + P_X (s_X − w_far)`;
- com o fato 1, `Far − Π* > s_X − w_far > 0`.

Isso explica a busca aleatória: das 448 calibrações no fio que chegaram ao teste da fuga, nenhuma
passou. Também explica a primeira busca, sem fio: as calibrações que bloqueavam a fuga tinham `A₀ < 0`,
e a inclinação `A₀ − Bθ` nunca zerava.

### 28.6. O piso salarial bloqueia a fuga: um contraexemplo numérico a R1 [08:54 de 18/12; numérico]

**A observação.** `InClass` (na referência, `NonseparableSignalModel.lean`) pede
`σ(x, y) ∈ [c, d + x]` q.c. **também para o σ que domina**. A fuga 4 paga `σ(0,0)` bem abaixo de
`w₀` (na força bruta, `−1,5` contra `w₀ = −0,26`). Com o piso `c = w₀ − cf` e `cf` pequeno, a célula
`(0,0)` só pune as ações baixas com `q(b)·[u(w) − u(c) + Φ(c, b) − Φ(w, b)]`. Com `r₀` pequeno, a
massa `q(0) = r₀ P₀(0)` também é pequena, e a punição não segura o agente longe das ações baixas.

`¬CliffAtOrBelowMinPay` continua valendo: basta um `w ∈ (c, w₀]`, onde `H(w, ·)` é ilimitada
inferiormente.

**O candidato.**

- calibração: a da seção 28.4 com `r₀ = 0,05` e `cf = 0,01` (`c = w₀ − 0,01`); `d` grande;
- `ν` é a contagem nos três pontos `(0,0)`, `(0,1)` e `(X,0)`;
- fio: `β = 0,0151`, `Π_y''(0) = −0,255`, `dΠ_y/du₀₁ = +0,0107` na parede;
- contrato vigente: `s(0) = w₀ = −0,2624`, `s(X) = 0,4152`, `Π* = 0,423587`;
- folga: `EU(0) − EU(b) ≥ 0,0085·b²` para `|b| ≤ 3`; `EU(−∞) = −1,30 < EU(0) = −1,1385`;
  `EU(+∞) = −∞`; margem distante `+0,18` (a parede é real).

**Testes globais** (`notas/h79r1_knife2o.py ... cf=0.01 r0=0.05`; a reavaliação contínua e os
reinícios estão em `notas/h79r1_knife2o_check.py`):

| teste | resultado |
|---|---|
| força bruta só-x (81 e 121 salários) | `Π*` exato, no contrato vigente |
| força bruta com `y`, 81 salários | `Π*` exato, no contrato vigente |
| força bruta com `y`, 121 salários até `s_X + 3` | `Π*` exato; ações `a' ≥ 0,5`: `−0,073` |
| força bruta com `y`, 201 salários | `+3·10⁻⁶` em `a' = −0,0225`: artefato da grade de ações (abaixo) |
| `W_y` convexo (passo `0,002` perto de `0`) | `Π*` só em `a' = 0` |
| `R_x` e `R_y` convexos | `−0,037` e `−0,0355` |
| 300 reinícios + Nelder–Mead em `(s₀₀, s₀₁, s_X)` | todos abaixo de `Π*` (o melhor, tipo `R_y`: `−0,035`) |

O `+3·10⁻⁶` da grade de 201 salários: reavaliado com a melhor resposta contínua do agente, o mesmo
contrato leva a `b* = −0,026` (não `−0,0225`) e o principal fica `1,5·10⁻⁴` **abaixo** de `Π*`.

**Robustez** (força bruta com 81 salários até `s_X + 2`): para `r₀ ∈ {0,02; 0,05; 0,1; 0,2}` e
`cf ∈ {0,01; 0,03; 0,1; 0,3}` (sete combinações), `y` nunca melhora, e as ações distantes perdem
de `0,016` a `0,080`. Com `r₀ = 0,5` e `cf = 0,05`, a fuga ainda vence (`+0,197`).

**As hipóteses de `valuable_of_informative`, conferidas no papel:**

- `Density`, `DerivsWellDefined` (`A = ℝ`), `DiffUnderIntegralAt` e `ZeroFreeAlongActions` (`q`, `p` e
  `P_X` positivos): resultados finitos e funções suaves;
- `FaNonpos`: `P₀' < 0`;
- `InFootnote21Class`: (16) falha em **toda** ação, porque `ℓ₀₀ − ℓ₀₁ = −(β + 3c₃b²) ≠ 0`;
- `PrincipalConcave` e `PrincipalMarginalUtilityPos`: `G(z) = z`;
- `AgentRiskAverse`: `u` é estritamente côncava e `Φ(·, b)` é convexa em `w`;
- `MarginalDisutilityPos`: `H_b = −V' − Φ_b < 0`, com `V' > 0` em todo `b`;
- `AgentMarginalUtilityPosAt` e `AgentMarginalUtilityDifferentiableAt`: `H_w = u' − Φ_w > 0`, e `H` é
  suave;
- `StrictlyInsideBand`: `c < w₀` e `d` grande;
- `hsep`, `hquad`, `hquadlb` e `hunique`: pela folga acima;
- `IsInformative`: `r(a)/(1 − r(a))` varia com `a`, então não há fatoração `g(x, y)·h(x, a)`;
- `IsSecondBest`: força bruta só-x e as famílias fechadas da seção 28.4.

**Em que folha da árvore o modelo cai** (consistência: se caísse num ramo provado, a numérica estaria
errada):

- `¬FarDistributionUnattractive` e `¬PayCeilingUnattractive`: `H(s_X, B) ↓ L > EU(0)` (margem `+0,18`);
- `¬BelowCliffMass`: na faixa `[c, w₀ + ε]`, `H(w₀ + ε, b)` é finita, e `P₀(b) → 0`;
- `¬IntegratedTemptationBounded`, `¬TemptationSlackBounded` e a falta de majorante: a tentação em
  `w₀` cresce como `e^{(1+λ−k_L)b}`, e a folga só como `e^{(1−k_L)b}`;
- ramos do cone e do perfil estável: para `Z` igual às células de `x = 0`, o certificado de Farkas
  `ψ₂ = 0`, `ψ₃ = 1`, `ψ₁ = −mrs(X)` existe, porque `mrs(0) < mrs(X)`. Os outros `Z` e os perfis
  estáveis não foram conferidos um a um. O fio é, por construção, o KKT com o IC no infinito, que é o
  que esses certificados descrevem.

**Conclusão (numérica, não é prova em Lean).** No fio da navalha, com piso salarial perto do
penhasco e célula `(0,0)` rara, `y` é informativo e não tem valor: **R1, como está formalizado, é
falso**, de forma não genérica (Chaigneau, Edmans e Gottlieb, com o IC no infinito). Então
`gap_farDistributionAttractive` não pode ser provado sem hipótese extra.

As versões corretas já provadas sem `sorry` continuam de pé, por exemplo com
`FarDistributionUnattractive` (`valuable_of_informative_of_routeFacts_of_farDist`), que este modelo viola.
Provar o contraexemplo em Lean pediria a otimalidade global (`IsSecondBest`) com funções
transcendentes. Isso é caro.

## 29. O R1 corrigido, versão oficial [09:07 de 18/12; provado em Lean]

`HolmstromProofs.H79R1.valuable_of_informative_corrected` (`HolmstromProofs/H79R1.lean`):

- **Hipóteses:** as da referência (sem `hunique`), mais:
  - `RouteEIWitness s a`: payoff limitado ou uma das três alternativas para payoff ilimitado
    (seções 14 e 17);
  - `FarDistributionUnattractive s a` (seção 26).
- **Prova:** `routeE_routeI_of_pay` dá `RouteE` e `RouteI`, e `lcd_dominates` (via
  `valuable_of_informative_of_routeFacts_of_farDist`) fecha.
- **Versão com payoff limitado:** `valuable_of_informative_corrected_of_boundedPayoff`, cuja única
  hipótese extra é `FarDistributionUnattractive`.
- **Axiomas:** `propext`, `Classical.choice` e `Quot.sound`. Os `#assert_not_depends` de `Checks.lean`
  excluem `sorryAx` e as três folhas abertas.

**Por que esta hipótese.** Ela é a que o contraexemplo da seção 28.6 viola: lá a margem distante é
`+0,18`, isto é, `H(s_X, B) ↓ L > EU_s(0)`. As outras hipóteses extras provadas (majorante, perfil
estável, folga, aversão ordenada) também excluem o contraexemplo, mas são mais técnicas. Esta tem
leitura econômica direta: longe, o agente não ganha só com a distribuição de resultados.

**Pendências, sem bloquear o resultado:**

- formalizar o contraexemplo (otimalidade global em Lean);
- procurar uma hipótese extra mais fraca que ainda exclua o contraexemplo;
- as folhas `gap_routeIDegenerate` e `gap_noRouteE` só afetam `valuable_of_informative_candidate`, não
  a versão corrigida.
