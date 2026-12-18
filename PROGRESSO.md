# Registro de progresso — Holmström (1979), itens em aberto

Cada entrada tem data e horário (fuso local). Status dos achados:
**[lido no código]**, **[hipótese]**, **[verificado com `lake build`]**.

---

## 2026-12-16 18:32 — Início

- Repositório de referência clonado em `../formal-economics` (pasta irmã deste projeto),
  commit `0747db1`. Somente leitura: nada foi editado lá. (O clone caiu primeiro uma pasta
  acima do lugar certo, por engano de caminho, e foi movido para `../formal-economics`.)
- `lean-toolchain` da referência: `leanprover/lean4:v4.31.0`. `lakefile.toml`: Mathlib
  `rev = "v4.31.0"`; bibliotecas `Rubinstein` (`book/lean`), `Exams` (`exams/lean`),
  `Papers` (`papers/lean`). `Papers.Holmstrom1979.*` importa `Rubinstein.Lecture03.*`.
  [lido no código]

## 2026-12-16 ~18:40 — Inspeção dos quatro itens (horário aproximado)

Em `ledger/STATUS.md` os itens abertos de Holmström são `STATED` (enunciado compila, prova
não feita). Mapa do que bloqueia cada um [lido no código]:

| Item | Declaração | Onde está o `sorry` | Infraestrutura já pronta |
|---|---|---|---|
| H79-P3 | `ValueOfInformation.lean :: SignalModel.valuable_iff_informative` | não no próprio arquivo: o único `sorry` do cone é `CertaintyEquivalentRule.lean:2912`, `aux_gen_ce_integrable_residual_unconfined` (caso residual da direção "não informativo ⇒ não valioso": integrabilidade de `G(x − t x)·f(·,a')` quando a cauda superior é pesada) | quase tudo; `H79-P3-fin` (versão com sinal finitamente suportado) está DONE |
| H79-R1 | `NonseparableValueOfInformation.lean :: GeneralSignalModel.valuable_of_informative` | o teorema inteiro (`:44`) | `aux_r1_dominates_of_routeFacts` (fecha a prova dados três fatos `auxR1RouteE/F/I`) e `aux_r1_dominates_of_bounded` (payoff limitado + fatias `A ∩ [a+ρ,∞)` compactas) já provados |
| H79-R3-conc | `DichotomousContract.lean :: exists_dichotomousContract_of_valuable_of_riskAverse_of_concave` | o teorema inteiro (`:81`) | nenhuma específica |
| H79-R4-P-conc | `ValueOfAdditionalSignal.lean :: valuable_given_iff_informative_given_of_riskAverse` | corpo pronto; único `sorry` em `AdditionalSignalCertaintyEquivalent.lean:2699` (análogo do residual de P3 para `Y₁ × Y₂`) | quase tudo |

Observações preliminares:

- P3 e R4-P-conc dependem de um lema residual do mesmo tipo (integrabilidade na cauda
  superior). É o último caso de uma análise de casos longa; não está claro que seja verdadeiro
  sem hipótese extra de integrabilidade. [hipótese]
- R1: o fato `auxR1RouteF` (cota uniforme de `∂H/∂w` sobre ações `b ≥ a + ρ`) pode falhar
  quando `A` não é limitado superiormente, p. ex. `H(w,b) = −e^{b−w}`. Isso não refuta R1 (a
  rota é só uma técnica de prova), mas mostra que o caso geral não sai de graça. [hipótese]
- R3-conc não tem `hsep`, `hquad`, `hquadlb`, `hreg`, `hzf`, `hG`, `hFa'`; a premissa
  "valioso" substitui parte delas, mas a prova teria de partir de um `σ` dominante dado. [hipótese]

Próximo passo: ler os registros de R1, R3-conc e R4-P-conc no ledger e decidir o alvo.

## 2026-12-16 ~18:45 — Permissões

- Criado `.claude/settings.local.json.proposto`; o usuário o renomeou para
  `.claude/settings.local.json` e reiniciou a sessão. Ele libera leitura de
  `../formal-economics`, edição dentro deste projeto, comandos de leitura no shell e
  `lake`/`lean`/`elan`; e **nega** edição/escrita em `../formal-economics`. Fica fora do git
  (`.gitignore`), assim como `.lake/`.

## 2026-12-16 18:49 — Escolha do alvo: H79-R1

- Lidos os registros de `H79-R3`, `H79-R3-conc` e o início de `H79-R1` no ledger. [lido no código]
- R3-conc: os 10 contraexemplos do ledger usam "valioso via salto para uma ação distante"
  com o sinal localmente não informativo. O companion não tem `hsep`/`hquad`/`hquadlb`/
  `hreg`/`hzf`, então a perturbação local dicotômica não tem base. Alto risco. [hipótese]
- Cone de importação de R1 sem `sorry`: não passa por `CertaintyEquivalentRule`. [lido no código]
- Escolha: **H79-R1** (justificativa no README).

## 2026-12-16 18:49 — Viabilidade de R1

- Nenhum contraexemplo encontrado para o enunciado de R1. [hipótese]
- A rota `RouteE/F/I` da referência não decorre das hipóteses no caso geral:
  - `RouteF` falha para `H(w,b) = −exp(b(1−w)) − b`, `A = (1,∞)`, `a = 2`, `c = 0`, que satisfaz
    `AgentRiskAverse`, `MarginalDisutilityPos`, `IsPreconnected A` e `a ∈ interior A`.
    Formalizado em `HolmstromProofs/H79R1RouteF.lean`. [escrito, não compilado]
  - `RouteE` (massa escapando para o infinito) e `RouteI` (convenção de Bochner com cauda
    `(b−a)²·h`, `∫x·h = ∞`): só esboços. [hipótese]

## 2026-12-16 18:49 — Configuração e prova

- `lean-toolchain` (`v4.31.0`), `lakefile.toml` (requer `FormalEconomics` em
  `../formal-economics`), `HolmstromProofs.lean`, `HolmstromProofs/H79R1.lean`,
  `HolmstromProofs/H79R1RouteF.lean`, `HolmstromProofs/Checks.lean`.
- `H79R1.lean`: `valuable_of_informative_candidate` (mesmo enunciado da referência), provado
  por casos. O `sorry` ficou só em `gap_farActions` (payoff limitado, `¬RouteF`) e
  `gap_unboundedPayoff`. Novos e provados (falta `lake build`): `of_boundedPayoff_of_routeF`
  e `isCompact_inter_Ici_of_isClosed_of_bddAbove`. [escrito, não compilado]
- README escrito com a tabela comparativa, a escolha, a viabilidade e a lista de riscos de
  compilação.

## 2026-12-16 19:15 — Compilação

- `elan` 4.5.0 instalado; toolchain `v4.31.0` baixado automaticamente pelo `lean-toolchain`.
- `lake update` gerou o `lake-manifest.json` (Mathlib em `fabf563a7c`, "bump toolchain to
  v4.31.0"); `lake exe cache get` concluiu sem erro.
- Primeiro `lake build`: `H79R1.lean` compilou de primeira. `H79R1RouteF.lean` teve um único
  erro: `le_or_lt` não existe nesta versão do Mathlib e foi trocado por `le_or_gt`.
- Segundo `lake build`: **sucesso** (2946 jobs). Avisos só nos `sorry` esperados
  (`gap_farActions`, `gap_unboundedPayoff` e o próprio R1 da referência).
  [verificado com `lake build`]
- `#print axioms` (`HolmstromProofs/Checks.lean`) [verificado com `lake build`]:
  - sem `sorryAx`: `of_routeFacts`, `of_boundedPayoff_of_routeF`,
    `of_boundedPayoff_of_compactUpperSlices`, `of_boundedPayoff_of_isClosed_of_bddAbove`,
    `routeF_not_implied_by_utility_hypotheses`;
  - com `sorryAx`: só `valuable_of_informative_candidate`, vindo de `gap_farActions` e
    `gap_unboundedPayoff`.

**Próximo passo:** atacar `gap_farActions` (payoff limitado, `A` ilimitado acima) com uma versão
de `RouteF` restrita às riquezas do conjunto bom da perturbação.

## 2026-12-16 19:29 — Análise de `gap_farActions`

- `RouteF` só entra em `far_excluded`, no ramo `b ≥ a+ρ`, como limite de `∂H/∂w` nas ações
  distantes; `best_response` e `dominates_caseA/C` recebem `hRF` explicitamente. [lido no código]
- Novo `HolmstromProofs/H79R1FarActions.lean` [verificado com `lake build`, 2947 jobs, sem
  `sorryAx` no `#print axioms`]:
  - `tangent_le`, `deriv_bounds`: concavidade ⇒ tangente acima e derivada entre diferenças;
  - `H_shift_le`: lema do envelope (ganho de deslocar a riqueza numa ação distante controlado por
    uma ação fixa `b' ≤ b`);
  - `routeF_of_farUtilityBoundedBelow` e a contrapositiva: `¬RouteF` ⇒ utilidade → `−∞` nas
    ações distantes, numa riqueza limitada;
  - `of_boundedPayoff_of_farUtilityBoundedBelow`: R1 com payoff limitado e utilidade das ações
    distantes limitada inferiormente (**proposta alternativa**, hipóteses fora do artigo).
- Esboço no papel (`notas/H79R1-gap-farActions.md`, seção 4): com a parte positiva da perturbação
  só em estados `s ≥ w*` e `inf_b P_b(s ≤ w*−δ) > 0`, a concavidade dá
  `EU_{s+tη}(b) ≤ (1 − tC/p)·EU_s(b) + tC·T·(1+1/p)`, uniforme em `b`; isso exclui as ações
  distantes sem `RouteF`. [hipótese]
- Compilou de primeira; nenhum nome de lema precisou de ajuste.

**Próximo passo:** ler `auxGenPert`/`auxR1Shadow` e o conjunto bom para ver se a perturbação de R1
pode ser localizada em estados de pagamento alto. Se sim, formalizar `far_excluded'`; se não,
procurar o contraexemplo no caso `inf_b P_b(s ≤ w*−δ) = 0`.

## 2026-12-16 19:40 — Perturbação da referência e o "penhasco"

- Commit `cc34b62` (análise de 19:29) na branch `holmstrom-r1`.
- Lidos `auxGenPert`, `auxGenGood`, `auxR1Shadow`, `trichotomy`, `dominates_caseA/C`,
  `InClass` [lido no código]: a perturbação é em utilidade na ação `a`; no conjunto bom
  `|σ_t − s| ≤ K|t|C` e `s ≥ c + 1/K`; `η` vem de três condições lineares obtidas de `¬(16)`;
  contratos ficam em `[c, d+x]`.
- Conclusão (notas, seções 6–8) [hipótese]: `RouteF` só é necessária em `[c + 1/(2K), …]`, não
  em `[c, …]`. Com `H_∞ = lim_{b→sup A} H(·,b)`, se `H_∞ > −∞` acima de `c` ("penhasco em `c` ou
  abaixo"), `far_excluded` passa sem `RouteF`. Se o penhasco fica acima de `c`, o caso se divide
  conforme a informatividade apareça nos estados seguros (fecha), só nos de penhasco com `η ≤ 0`
  possível (fecha), ou só com o sinal errado (resíduo aberto, que não refuta R1).
- Nada novo em Lean nesta entrada.

**Próximo passo:** formalizar a seção 8 da nota. Os itens 1–2 são curtos. O item 3 exige copiar e
adaptar `far_excluded`/`best_response`/`dominates_caseA/C` (centenas de linhas).

## 2026-12-16 20:00 — Caso "penhasco em `c` ou abaixo" provado

- Novo `HolmstromProofs/H79R1Cliff.lean` [verificado com `lake build`, sem `sorryAx` no
  `#print axioms`]:
  - `lcRouteFAbove` (`RouteF` só para `w ≥ c + γ`); `lc_pert_diff_bound`, `lc_delta_abs_le`,
    `lc_far_excluded` adaptados para precisar só dela (o pagamento perturbado fica em
    `[c + 1/(2K), d + K + 1]`);
  - `lc_best_response`, `lc_dominates_caseA`, `lc_dominates_caseC`: cópias literais da referência,
    extraídas com `sed`, com `hRF` trocado por `hfar : lcFarExcl M s a η` (**duplicação
    sinalizada**);
  - `lc_dominates_of_routeFAbove`, `CliffAtOrBelowMinPay`, `routeFAbove_of_cliff` (concavidade dá a
    cota inferior entre os extremos, monotonicidade na ação dá a superior, e a tangente dá a
    derivada), `of_boundedPayoff_of_cliff` (**proposta alternativa**).
- `HolmstromProofs/Concave.lean`: `tangent_le` e `deriv_bounds` saíram de `H79R1FarActions.lean`
  para quebrar o ciclo de importação.
- `H79R1.lean`: `gap_farActions` agora é provado por casos; a dívida foi para o lema mais estreito
  `gap_cliffAboveMinPay` (penhasco acima de `c`).
- Único erro de compilação: faltava `0 ≤ |c|` para um `linarith`.

**Próximo passo:** `gap_cliffAboveMinPay` (nota, seção 7.4: perturbação de sinal restrito) ou
`gap_unboundedPayoff`.

## 2026-12-16 20:23 — Penhasco acima de `c`: faixa segura informativa provada

- Correção de rumo: o critério certo é **derivada limitada**, não utilidade limitada
  inferiormente. No exemplo `−exp(b(1−w)) − b`, a utilidade vai a `−∞` em toda riqueza, mas
  `∂H/∂w ≤ 2` em `[3/2, hi]` (`exModel_routeFOn`). [verificado com `lake build`]
- Novo `HolmstromProofs/H79R1Band.lean` [verificado com `lake build`, sem `sorryAx`]:
  `lcRouteFOn`; `lcb_pert_diff_bound`/`lcb_delta_abs_le`/`lcb_far_excluded` (perturbação suportada
  numa faixa de pagamentos); `lcb_trichotomy` (a tricotomia genérica da referência aplicada a
  `ν.restrict S`, com `η` estendida por zero); `SafeInformativeBand`, `lc_dominates_of_safeBand`,
  `of_boundedPayoff_of_safeBand` (**proposta alternativa**). Compilou com um único ajuste
  (`IntegrableOn.mono_measure` em vez de `Integrable.mono_measure` num passo).
- `H79R1.lean`: `gap_cliffAboveMinPay` provado por casos; a dívida ficou em `gap_noSafeBand`
  (informatividade só onde `∂H/∂w` explode, ou TMS constante só na faixa informativa).
- Nota, seção 9.

**Próximo passo:** `gap_noSafeBand` exige uma tricotomia em cone (perturbação `η ≤ 0` nos estados
do penhasco), ou então atacar `gap_unboundedPayoff`.

## 2026-12-16 20:38 — Sem faixa segura: ação alta pouco atraente provada

- Em vez da tricotomia em cone, uma condição mais simples. Se alguma ação `B ≥ a` dá menos que
  `EU_s(a)` em todo pagamento de `[c, d + X]`, as ações `≥ B` ficam excluídas para qualquer
  contrato, e em `[a, B]` a derivada é limitada. Isso vale sem `RouteF` e com a tricotomia
  original.
- Novo `HolmstromProofs/H79R1HighAction.lean` [verificado com `lake build`, sem `sorryAx`]:
  `HighActionUnattractive`, `lch_far_excluded`, `lch_dominates`,
  `of_boundedPayoff_of_highActionUnattractive` (**proposta alternativa**) e
  `exH_highActionUnattractive` (o exemplo inteiro fica coberto). Compilou de primeira.
- `H79R1.lean`: `gap_noSafeBand` provado por casos; a dívida ficou em
  `gap_highActionsAttractive` (toda ação alta continua atraente em algum pagamento).
- Nota, seção 10.

**Próximo passo:** `gap_highActionsAttractive` (tricotomia em cone, ou um contraexemplo do tipo
"tangente + raiz") ou `gap_unboundedPayoff`.

## 2026-12-16 20:56 — Ações altas atraentes: teto de `s` e análise do resíduo

- A condição de ação alta agora usa só os pagamentos até o teto de `s`
  (`PayCeilingUnattractive`), não a faixa inteira da classe. A exclusão das ações distantes
  (`lch_far_excluded'`) não precisa mais de payoff limitado. [verificado com `lake build`, sem
  `sorryAx`]
- `of_boundedPayoff_of_payCeiling` (**proposta alternativa**) provado; o resultado anterior virou
  corolário.
- `gap_highActionsAttractive` ficou mais estreito: toda ação alta continua atraente em algum
  pagamento até o teto de `s`.
- Nota, seção 11: análise do resíduo. A otimalidade de `s` não dá contradição. Uma tricotomia em
  cone (com `η ≤ 0` perto do penhasco) resolveria o caso em que a versão unilateral de (16) falha,
  mas pede separação de convexos e monotonicidade de `H` em `w` para toda ação. Se a versão
  unilateral valer, nenhuma perturbação local domina, e só um argumento global decide R1.

**Próximo passo:** `gap_unboundedPayoff`, ou a tricotomia em cone (trabalho grande).

## 2026-12-16 21:25 — Modelo com penhasco e limite finito (lado da utilidade do resíduo)

- Novo `HolmstromProofs/H79R1CliffModel.lean` [verificado com `lake build`, sem `sorryAx`]:
  `H(w, b) = −exp(−w) − (exp(b(1−w)) − 2)/b`, `A = (1, ∞)`, `c = 0`. Para todo modelo com
  esse `A`, `H` e `c`: valem as hipóteses de R1 que só envolvem `H`; `RouteF` falha; o penhasco
  fica em `w = 1 > c`; a derivada é limitada acima do penhasco; e toda ação alta continua
  atraente em pagamentos `≥ 1` (`H(w, b) > −exp(−w)`), logo o teto de `s` não é pouco atraente
  quando `EU_s(a) ≤ −exp(−S)`.
- Falta a parte que depende de `ν`, `f` e `G` (um `s` segundo melhor nesse modelo); teste
  numérico em andamento.

## 2026-12-16 21:29 — Instância numérica do modelo do penhasco

- Script `notas/h79r1_cliff_numeric.py` (fora do Lean). Com `f(x,b) ∝ exp(2(1−1/b)x/10)` e sinal
  informativo só em `x = 0`, o ganho do sinal é `5,2·10⁻³` e não muda com `B_max ∈ {5, 20, 80}`.
  O segundo melhor paga `0 < 1` no estado informativo, e as ações distantes se excluem sozinhas.
- Conclusão (nota, seção 12): em modelos discretos o resíduo não é genérico. Ele exige pagamento
  encostando no penhasco nos estados informativos, ou massa das ações distantes sumindo rápido
  demais abaixo dele.
- Limitação: `s = c` no estado baixo viola `StrictlyInsideBand`; o teste não prova nada.

**Próximo passo:** formalizar o caso "pagamento estritamente abaixo do penhasco com massa não
desprezível", ou `gap_unboundedPayoff`.

## 2026-12-16 21:58 — Massa abaixo do penhasco provada; lacuna reduzida a `gap_payTouchesCliff`

- Novo `HolmstromProofs/H79R1BelowCliff.lean` [verificado com `lake build`, sem `sorryAx`]:
  - `BelowCliffMass`: uma ação alta pode ser atraente em pagamentos altos, desde que seja punida
    o bastante nos estados pagos perto ou abaixo do penhasco (`EU_σ(b) ≤ T + (m − T)·P`).
  - `belowCliffMass_of_payCeiling`: generaliza o teto pouco atraente (caso `Z = ∅`).
  - `lcm_far_excluded`, `lcm_dominates`, `of_boundedPayoff_of_belowCliffMass` (**proposta
    alternativa**).
  - `clModel_belowCliffMass`: no modelo do penhasco, estados pagos `≤ w₀ < 1` com massa
    limitada por baixo bastam, mesmo com as ações altas atraentes em pagamentos altos.
- `H79R1.lean`: `gap_highActionsAttractive` provado por casos. A dívida ficou em
  `gap_payTouchesCliff` (sem `BelowCliffMass`: o pagamento dos estados informativos encosta no
  penhasco, ou a massa abaixo dele some sob as ações altas).
- Nota, seção 13. Modo de trabalho: autônomo, com leitura e edição pelas ferramentas dedicadas.

**Próximo passo:** `gap_unboundedPayoff`.

## 2026-12-16 22:08 — Payoff ilimitado com razão de verossimilhança limitada

- Novo `HolmstromProofs/H79R1Unbounded.lean` [verificado com `lake build`, sem `sorryAx`]:
  `LocalLikelihoodRatioBound` (`f(·, b') ≤ K·f(·, b)` para ações perto de `a`), `lcu_routeI` e
  `lcu_routeE` (convergência dominada). Compilou de primeira.
- `H79R1.lean` reorganizado: `routeE_routeI_of_pay` dá as rotas a partir de payoff limitado ou
  razão limitada; a árvore `gap_farActions` … `gap_payTouchesCliff` recebe `RouteE` e `RouteI`, e
  passa a cobrir o payoff ilimitado com razão limitada. `gap_unboundedPayoff` foi substituído por
  `gap_unboundedNoLikelihoodBound` (payoff ilimitado **e** razão ilimitada perto de `a`).
- Dívida de `valuable_of_informative_candidate`: só `gap_payTouchesCliff` e
  `gap_unboundedNoLikelihoodBound`.
- Nota, seção 14.

## 2026-12-16 22:19 — Terceira testemunha: utilidade limitada

- `H79R1Unbounded.lean` [verificado, sem `sorryAx`]: `UtilityBoundedNear`,
  `PrincipalIntegrableNear`, `lcu_routeE_of_utility` (prova da referência por Scheffé, com a cota
  na utilidade e não no payoff), `RouteEIWitness` (três testemunhas) e `lcu_routeE_routeI`.
- `clModel_utilityBoundedNear`: no modelo do penhasco a utilidade é limitada perto de `a > 1` para
  todo contrato `s ≥ 0`, qualquer que seja o payoff.
- `H79R1.lean`: `hpay : RouteEIWitness`; o resíduo `gap_unboundedNoLikelihoodBound` virou
  `gap_noRouteWitness` (nenhuma das três testemunhas).
- Dívida: `gap_payTouchesCliff` e `gap_noRouteWitness`. Nota, seção 14.1.

**Próximo passo:** voltar a `gap_payTouchesCliff` (a dívida principal, que vale em todos os
regimes de payoff com testemunha).

## 2026-12-16 22:39 — Tentação integrada

- Novo `HolmstromProofs/H79R1Temptation.lean` [verificado, sem `sorryAx`]:
  `IntegratedTemptationBounded` (cota em `E_b[|∂H/∂w (s, b)|]` nas ações altas), `lci_delta_le`
  (concavidade), `lci_far_excluded` e `lci_dominates`.
- `gap_payTouchesCliff` agora é provado por casos; a dívida ficou em `gap_temptationUnbounded`.
- Nota, seção 15 [hipótese, analítico]: exemplo no modelo do penhasco em que a perturbação que
  sobe um pagamento logo abaixo do penhasco dá ganho `≈ 1 − exp(−bτ)` às ações muito altas, que
  não vai a 0 de modo uniforme. É o primeiro mecanismo em que a abordagem local quebra.
- Edição de arquivos só pelas ferramentas de edição: `sed -i` pedia autorização.

**Próximo passo:** perturbação **unilateral** (só baixar o pagamento abaixo do penhasco), que pede
uma tricotomia em cone.

## 2026-12-16 22:56 — Tricotomia em cone, parte abstrata

- Observação: a imagem do cone de direções (`η ≤ 0` em `Z`) pelos três funcionais da tricotomia
  é um cone de `ℝ³`. Basta Hahn–Banach em dimensão finita, sem a dualidade `L¹/L^∞` prevista na
  seção 11.3.
- Novo `HolmstromProofs/H79R1Cone.lean` [verificado, sem `sorryAx`]: `cone_alternative`. Ou
  existe direção de melhora no cone, ou existe certificado de Farkas.
- Nota, seção 16 [análise]: com multiplicador `μ ≠ 0` e sinal informativo em `Z`, vale a direção
  de melhora. O certificado é a versão unilateral de (16).

**Próximo passo:** instanciar o cone com `auxGenTest` e traduzir o certificado em afirmações q.c.

## 2026-12-16 23:37 — Tricotomia em cone, versão em teoria da medida

- `H79R1Cone.lean` [verificado, sem `sorryAx`]: `aux_cone_indicator_mem` e
  `aux_cone_trichotomy`. O certificado de Farkas vira `g = 0` q.c. fora de `Z` e `g ≤ 0` q.c. em `Z`.
- Retomado às 23:31 por temporizador, depois da pausa por limite de uso da sessão.
- Nota, seção 16.1.

**Próximo passo:** exclusão das ações distantes para `η ≤ 0` em `Z` (tentação integrada fora de
`Z` e parte negativa de `∂H/∂w` em `Z`) e ligação com `lc_dominates_caseA`.

## 2026-12-16 23:52 — Ações distantes para direções do cone

- `H79R1Cliff.lean` [verificado]: exclusão unilateral `lcFarExclPos` (só `t ≥ 0`), com
  `lc_best_response`, `lc_dominates_caseA'` e `lc_dominates_caseC'`. Os nomes antigos continuam
  valendo via `lcFarExcl.toPos`, e o build completo passa (commit próprio).
- Novo `HolmstromProofs/H79R1ConeFar.lean` [verificado, sem `sorryAx`]: `lcz_sigma_le`,
  `coneWeight`, `ConeTemptationBounded`, `lcz_delta_le`, `lcz_far_excluded` e
  `lcz_dominates_caseA`. Compilou de primeira.
- Nota, seção 16.2: no modelo do penhasco, o exemplo da seção 15 deixa de ser obstáculo para
  direções do cone.

**Próximo passo:** produzir `η₀` (nula em `Z`, `ℓ₂ η₀ = 1`) e tratar o certificado de Farkas,
para reduzir `gap_temptationUnbounded`.

## 2026-12-17 00:04 — Direção `η₀` e corte de `gap_temptationUnbounded`

- `H79R1ConeFar.lean` [verificado, sem `sorryAx`]: `ConeCertificate`, `ConeDirectionAvailable`,
  `lcz_coneDirection` (constrói `η₀` nula em `Z` com `ℓ₂ η₀ = 1` e aplica a tricotomia em cone) e
  `lcz_dominates` (R1 com cone utilizável).
- `gap_temptationUnbounded` agora é provado por casos; a dívida passou para
  `gap_noConeDirection` [`sorry`]. Build e `Checks.lean`: `sorryAx` só via `gap_noConeDirection`
  e `gap_noRouteWitness`.
- Nota, seção 16.3: o certificado significa `y` não informativo em `Zᶜ` (`ψ₂ ≠ 0`) ou partilha de
  primeiro ótimo em `Zᶜ` (`ψ₂ = 0`) [esboço, não formalizado].

**Próximo passo:** formalizar essa leitura do certificado e a versão do caso C para `Z`.

## 2026-12-17 00:14 — Leitura formal do certificado

- `H79R1ConeFar.lean` [verificado, sem `sorryAx`]: `lcz_mrs_pos`, `coneCertificate_cases` e
  `noConeDirection_cases`. O certificado em `Z` significa escore em `a` função só de `x` em `Zᶜ`,
  ou `mrs ≡ α > 0` em `Zᶜ` com `mrs ≤ α` em `Z`. Compilou de primeira.
- A dívida não mudou: `gap_noConeDirection` e `gap_noRouteWitness`.
- Nota, seção 16.4: o caso do escore é local, e `IsInformative` é global, então não há
  contradição direta com `hinf`.

**Próximo passo:** decidir entre propor uma hipótese local de informatividade em `a` (proposta
alternativa) e tratar o caso de primeiro ótimo em `Zᶜ` (versão do caso C para `Z`).

## 2026-12-17 00:28 — Caso C fora de `Z`

- Novo `HolmstromProofs/H79R1ConeC.lean` [verificado, sem `sorryAx`]: `aux_cone_offZ_direction`
  (direção nula em `Z` com `ℓ₁ = 0` e `ℓ₂ = 1`, via funcional que anula a imagem),
  `lcz_dominates_caseC` (caso C com `mrs ≡ α` só no suporte de `η`, e `α > 0`, `R > 0` como
  hipóteses), `lcz_offZ_direction`, `ConeFirstBestAvailable`, `lcz_dominates_firstBest` e
  `noCone_score`. Compilou de primeira.
- `gap_noConeDirection` agora é provado por casos; a dívida passou para `gap_noConeFirstBest`
  [`sorry`]. Build com 8595 jobs; `sorryAx` só via `gap_noConeFirstBest` e `gap_noRouteWitness`.
- Nota, seção 16.5: o resíduo é `R ≤ 0`, ou escore em `a` só dependente de `x` fora de todo `Z`
  com tentação em cone limitada.

**Próximo passo:** `R < 0` com a direção espelhada (agente descendo), e testar um `Z`
intermediário (estados com `∂H/∂w (s, b) ≥ 0` nas ações altas).

## 2026-12-17 00:38 — Caso C espelhado (`R < 0`)

- `H79R1ConeC.lean` [verificado, sem `sorryAx`]: `lcz_dominates_caseC_neg`, com o agente descendo
  para `a' < a`. `ConeFirstBestAvailable` passou a pedir `R ≠ 0`, e `lcz_dominates_firstBest`
  trata os dois sinais.
- O resíduo `gap_noConeFirstBest` agora é: `R = 0` exatamente, ou escore em `a` só dependente de
  `x` fora de todo `Z` com tentação em cone limitada.
- Comandos passaram a rodar um por vez, sem `;`, redirecionamento ou variáveis de shell, que
  geravam pedidos de permissão.

**Próximo passo:** estudar o caso (b) com um `Z` intermediário, ou o caso `R = 0`.

## 2026-12-17 00:45 — Filtro da tentação em cone

- Novo `HolmstromProofs/H79R1ConeFilter.lean` [verificado, sem `sorryAx`]: `coneWeight_anti`,
  `coneWeight_inter_le`, `coneTemptationBounded_empty_iff`, `cone_integrand_aesm`,
  `coneTemptationBounded_mono`, `coneTemptationBounded_inter` e `noCone_score_inter`.
- Leitura: no resíduo `gap_noConeFirstBest` com `R ≠ 0`, os `Z` com tentação em cone limitada
  formam um filtro próprio, e `y` só pode ser informativo em `a` no núcleo desse filtro (nota,
  seção 16.7).
- Build com 8596 jobs; a dívida segue em `gap_noConeFirstBest` e `gap_noRouteWitness`.

**Próximo passo:** decidir entre uma hipótese de informatividade com tentação limitada (proposta
alternativa) e atacar `gap_noRouteWitness`.

## 2026-12-17 00:56 — Quarta testemunha para `RouteE`/`RouteI`

- `lcu_routeE_of_tail` em `HolmstromProofs/H79R1Unbounded.lean` [verificado, sem `sorryAx`]:
  `RouteE` vale com utilidade do agente limitada inferiormente e cauda superior uniformemente
  integrável perto de `a`. A prova trunca em `M₀`, aplica Scheffé à parte limitada e soma a
  cauda.
- `RouteEIWitness` ganhou o quarto disjunto (com `PrincipalIntegrableNear`), e a árvore de casos
  não mudou. O resíduo `gap_noRouteWitness` agora exige uma cauda superior não UI (ou um
  principal não integrável, ou uma utilidade sem cota inferior). Nota, seção 14.2.

## 2026-12-17 01:08 — `RouteE` só com a cauda superior

- `lcu_routeE_of_upperTail` [verificado, sem `sorryAx`]: a cota inferior de `lcu_routeE_of_tail`
  é dispensável. Com truncagem dupla `max(min(H, M₀), −K)`, a cauda inferior entra com sinal
  negativo e só precisa ser pequena em `b₀` (convergência dominada).
- O quarto disjunto de `RouteEIWitness` agora é `UtilityUpperTailUI ∧ PrincipalIntegrableNear`.
  `gap_noRouteWitness` fica restrito a uma cauda superior não UI ou a um principal não
  integrável (nota, seção 14.2).

## 2026-12-17 01:19 — Payoff uniformemente integrável basta

- `PayoffUINear a`: primeiro momento e cauda `(|x| − N)⁺` uniformemente pequena perto de `a`.
  Generaliza o payoff limitado da referência.
- Provados [verificado, sem `sorryAx`]:
  - `aux_H_antitoneOn`: `H(w, ·)` é decrescente em intervalos dentro de `A`.
  - `principalIntegrableNear_of_moment`: `|G(x − s)| ≤ C₀ + C₁|x|` na faixa.
  - `upperTailUI_of_payoffUI`: `H(s, b) ≤ α + β|x|` na janela.
  - `routeEIWitness_of_payoffUI`.
- `gap_noRouteWitness` agora exige que o payoff não seja UI perto de `a` (nota, seção 14.3).

## 2026-12-17 01:20 — Análise do subcaso `R = 0` [hipótese]

- A prova da referência de `R > 0` (`R_pos`, Proposição 1) usa comonotonicidade global vinda de
  Borch. No resíduo do cone só vale `mrs ≤ α` em `Z`, e a comonotonicidade pode falhar entre `Z`
  e `Zᶜ`. Nota, seção 16.8, sem Lean novo.
- README: a linha de `gap_noRouteWitness` agora descreve o resíduo atual (payoff não UI).

## 2026-12-17 01:24 — R1 com payoff UI depende só do cone

- `valuable_of_informative_of_payoffUI` [verificado; `sorryAx` só via `gap_noConeFirstBest`]:
  as hipóteses da referência mais `PayoffUINear a`, proposta alternativa sinalizada no README e
  na nota (seção 16.9).

## 2026-12-17 01:39 — Colagem: cobertura enumerável fecha o ramo do escore

- Novo `HolmstromProofs/H79R1ConeCover.lean` [verificado, sem `sorryAx`]: `ConeFilterCovers`,
  `coneAccInter`, `coneAccInter_subset`, `coneAccInter_antitone`, `coneAccInter_mem`,
  `eq16At_of_coneFilterCovers` e `false_of_coneFilterCovers`.
- No resíduo de `gap_noConeFirstBest` com `R ≠ 0`, uma sequência em `𝓕` de interseção nula dá
  `Eq16At a` (colagem por `limUnder`), o que contradiz `AuxR1Setup.no16`. O ramo do escore se
  reduz a uma obstrução só de tentação: `𝓕` não cobre o espaço.
- **Correção:** a ressalva "local vs global" (nota, seção 16.4, e README) estava errada. A
  referência já liga o escore local à informatividade global via `aux_r1_not_eq16At` e `h21`.
  Ressalva corrigida e marcada como tal.
- O subcaso `R = 0` segue congelado. `gap_noConeFirstBest` não foi reestruturado: o lema está
  provado, mas ainda não corta o `sorry`. Build com 8597 jobs.

## 2026-12-17 01:47 — `gap_noConeFirstBest` dividido em duas dívidas

- `gap_noConeFirstBest` agora é provado por casos [verificado; `sorryAx` só pelas folhas]:
  - `R = 0` vai para `gap_coneRZero`, congelado;
  - `R ≠ 0` com cobertura cai em contradição por `false_of_coneFilterCovers`;
  - `R ≠ 0` sem cobertura vai para `gap_noConeCover`.
- Folhas abertas de R1: `gap_coneRZero`, `gap_noConeCover` e `gap_noRouteWitness`. README,
  `Checks.lean` e nota (seção 16.11) atualizados.

## 2026-12-17 01:56 — Cobertura a partir da condição suficiente

- Provados em `HolmstromProofs/H79R1ConeCover.lean` [verificado, sem `sorryAx`]:
  `TemptationRatioMajorized`, `coneTemptationBounded_univ_of_mono`,
  `coneTemptationBounded_of_majorant`, `coneFilterCovers_of_majorant` e `false_of_majorant`.
- Com `H_w ≥ 0` nas ações altas e um majorante mensurável `K` da razão de tentação, os conjuntos
  `{n < K}` estão no filtro e têm interseção vazia. Logo `ConeFilterCovers`, e o ramo `R ≠ 0` cai
  em contradição.
- `gap_noConeCover` fica restrito aos casos sem esse majorante (ou com `H_w < 0` em alguma ação
  alta). A árvore de casos não foi alterada. Nota, seção 16.12.

## 2026-12-17 02:03 — Majorante na árvore e corolário sem `sorry`

- `gap_noConeFirstBest` ganhou o caso "condição do majorante" (`H_w ≥ 0` nas ações altas e
  `TemptationRatioMajorized`), fechado por `false_of_majorant`. `gap_noConeCover` passa a exigir
  que essa condição falhe (`hmaj`) [verificado].
- Novo `valuable_of_informative_of_payoffUI_of_majorant`. Proposta alternativa: payoff UI,
  `R ≠ 0` e condição do majorante, sem `hunique`. **Sem `sorryAx`** [verificado com
  `#print axioms`].
- README, `Checks.lean` e nota (seção 16.13) atualizados.

## 2026-12-17 02:25 — Exemplo normal com o penhasco

- Novo `HolmstromProofs/H79R1NormalModel.lean` [verificado, sem `sorryAx`]. Com a família normal
  de locação, `H = clH`, `A = (1, ∞)` e `G = id`, valem:
  - `PayoffUINear`;
  - `H_w ≥ 0`;
  - `TemptationRatioMajorized` (todo `s` mensurável);
  - `R > 0` (contratos constantes);
  - `Density`.
- `nmModel_majorantBranch` junta, num modelo concreto, as quatro hipóteses extras do corolário
  `valuable_of_informative_of_payoffUI_of_majorant`.
- As hipóteses da referência (segundo ótimo etc.) não são mostradas nesse modelo.
  `gap_coneRZero` segue congelado. README (8598 jobs), `Checks.lean` e nota (seção 16.14)
  atualizados.

## 2026-12-17 07:19 — Subcaso `R = 0` sob cobertura; `gap_coneRZero` removido

- Avaliada uma proposta de três caminhos para `R = 0` (nota, seção 16.15). O desacoplamento
  variacional trava nas ações distantes, não na taxa de `a(ε) − a`, que a referência já controla.
  Reaproveitar o cone funciona sob cobertura. Sem cobertura, `R = 0` trava no mesmo ponto que
  `R ≠ 0`.
- Novo `HolmstromProofs/H79R1ConeRZero.lean` [verificado, sem `sorryAx`]:
  `noCone_score_or_firstBest`, `false_of_coneFilterCovers_of_RZero` (cobertura com `R = 0` dá
  `Eq16At a` ou Borch global, e então `R > 0` por `R_pos`), `false_of_coneFilterCovers_all` e
  `false_of_majorant_all` (qualquer sinal de `R`).
- `eq16At_of_antitone_scores` (colagem genérica) movido para `H79R1ConeCover.lean`;
  `eq16At_of_coneFilterCovers` passou a usá-lo, com o mesmo enunciado.
- `gap_coneRZero` removido. `gap_noConeCover` não pede mais `R ≠ 0` (a dívida fica mais forte;
  é um gap nosso, nenhuma definição da referência mudou). Restam duas folhas com `sorry`:
  `gap_noConeCover` e `gap_noRouteWitness` [verificado com `#print axioms`].
- `valuable_of_informative_of_payoffUI_of_majorant` perdeu a hipótese `R ≠ 0`, continua sem
  `sorryAx` [verificado]. `nmModel_majorantBranch` agora vale para todo `s` mensurável.
- `R = 0` **sem** cobertura não foi excluído; está dentro de `gap_noConeCover`.
- `lake build` passa (8599 jobs). README, `Checks.lean` e nota (seções 16.8, 16.11, 16.13, 16.14
  e 16.15) atualizados.

## 2026-12-17 07:37 — `gap_noConeCover` congelado; rotas `RouteE`/`RouteI` refinadas

- `gap_noConeCover` congelado depois de uma segunda avaliação externa (nota, seção 16.16). As
  hipóteses "utilidade separável" e "cota uniforme de `H_w`" dão o `RouteF` da referência e não são
  novas; a folha só vive em modelos não separáveis com `H_w` ilimitado em `b` e sem majorante
  mensurável. Referências de literatura não verificadas.
- `gap_noRouteWitness` substituído por `gap_noRouteFacts` (`¬(RouteE ∧ RouteI)`), provado por
  casos. A testemunha `hpay` saiu de toda a cadeia `gap_farActions` … `gap_noConeCover`: nenhum
  lema provado a usava, e as dívidas ficaram mais gerais [verificado].
- Novo `HolmstromProofs/H79R1RouteFacts.lean` [verificado, sem `sorryAx`]:
  `agentIntegrable_near_of_quad` (a utilidade do agente é integrável numa vizinhança furada de `a`
  só pelas duas cotas quadráticas) e `not_routeI_iff` (`RouteI` falha exatamente com `R = 0`,
  utilidade do principal `0` em `a` e não integrabilidade acumulando em `a`).
- Folhas com `sorry`: `gap_noConeCover` (congelada), `gap_routeIDegenerate` e `gap_noRouteE`
  [verificado com `#print axioms`].
- Análise (não formalizada) de `gap_routeIDegenerate`: artefato da normalização de `G` com o
  valor-lixo da integral de Bochner. Com `G + κ` o modelo é economicamente idêntico, mas
  `DiffUnderIntegralAt` falha. `gap_noRouteE` é questão de regularidade (melhor resposta exata).
- `lake build` passa (8600 jobs). README, `Checks.lean` e nota (seções 16.16 e 17) atualizados.

## 2026-12-17 07:57 — Corolários com `RouteE` e `RouteI` como hipótese; folhas congeladas

- Novo `valuable_of_informative_of_routeFacts` (proposta alternativa: hipóteses da referência
  mais `RouteE` e `RouteI`), com a dívida só em `gap_noConeCover` [verificado com
  `#print axioms`].
- Novo `valuable_of_informative_of_routeFacts_of_majorant` (mais `H_w ≥ 0` nas ações altas e
  `TemptationRatioMajorized`), **sem `sorry`** [verificado: só `propext`, `Classical.choice`,
  `Quot.sound`].
- As versões com `PayoffUINear a` viraram casos destas (o payoff UI dá as duas rotas); enunciados
  inalterados e `valuable_of_informative_of_payoffUI_of_majorant` continua sem `sorry`
  [verificado].
- Congeladas as três folhas: `gap_noConeCover`, `gap_noRouteE` e `gap_routeIDegenerate`. Esta
  última decorre da convenção do Mathlib `∫ = 0` para funções não integráveis (nota, seção 18).
- `lake build` passa (8600 jobs). README, `Checks.lean` e nota (seção 18) atualizados.

## 2026-12-17 10:56 — Rotas diante das testemunhas; exemplo separador; revisão da nota

- Novo `routeI_iff_principalIntegrableNear` em `H79R1RouteFacts.lean` [verificado, sem
  `sorryAx`]. Sob `DiffUnderIntegralAt` e a viabilidade, `RouteI ⇔ PrincipalIntegrableNear`.
- Observação matemática **não verificada em Lean**: com `H_w ≥ 0`, `RouteE` dá
  `UtilityUpperTailUI`, por um piso uniforme, Fatou, Scheffé e compacidade em `L¹` (nota, seção
  19.2). Logo, sob as hipóteses do corolário do majorante, `RouteE ∧ RouteI` dá a quarta
  testemunha, e o ganho sobre `RouteEIWitness` é só de forma.
- Novo `H79R1EscapeModel.lean` [verificado, sem `sorryAx`]: `esModel_routeFactsMajorantBranch`
  prova juntos `¬ PayoffUINear 2`, `RouteE`, `RouteI`, `H_w ≥ 0`, `TemptationRatioMajorized` e a
  terceira testemunha. O ganho de `…_of_routeFacts_of_majorant` sobre a versão com
  `PayoffUINear` é real. `DiffUnderIntegralAt` só conferido no papel. Hipóteses da referência não
  provadas; com contrato constante faltam o segundo ótimo e as cotas quadráticas, e `F_a ≤ 0`
  falha.
- `Checks.lean` ganhou `#assert_depends` e `#assert_not_depends` [verificado]. Os corolários
  `…_of_routeFacts` e `…_of_payoffUI` não dependem das folhas de rotas e dependem de
  `gap_noConeCover`. A primeira versão do verificador não lia o corpo dos teoremas e aprovava as
  negativas sem checar nada; os controles positivos com `valuable_of_informative_candidate`
  pegaram o erro, que foi corrigido.
- Nota revisada por inteiro: resumo do estado atual no topo, notas de atualização nas seções
  superadas (14, 14.3, 16.9, 16.11, 16.13, 16.15, 17) e correção da seção 18, que afirmava
  generalidade além das testemunhas. Nova seção 19.
- `lake build` passa (8601 jobs).

## 2026-12-17 11:16 — Núcleo `gap_noConeCover` no papel (nota, seção 20)

Só análise; nenhuma linha de Lean mudou.

- **Achado [esboço no papel]:** `lcz_delta_le` majora `σ − s` pelo módulo e perde o
  cancelamento. Mantendo o sinal na tangente (com erro de segunda ordem absorvido por um `θ > 0`),
  obtém-se o cone `K_θ`. Ele contém todos os cones antigos e admite direções que sobem o pagamento
  num conjunto selvagem e baixam em outro.
- **Fecha no papel:** perfil de tentação estável (`w_b ≈ T(b)·q`) com `q/f` função de `x`. O
  certificado vira `g = −c q` e dá `Eq16At a`, contra `no16`. Inclui o mecanismo da seção 15.
- **Candidatos a falha de R1 na versão formal [hipótese]:**
  - restrição ativa "no infinito" com `ψ₂ = 0`, o análogo de `μ = 0`;
  - tentação errante, que se concentra em conjuntos que varrem o núcleo.

  Nenhum é contraexemplo: falta resolver o segundo ótimo com `y`.
- Plano de formalização do caso que fecha registrado na nota (cinco etapas, custo alto).

## 2026-12-17 23:56 — Perfil de tentação estável em Lean; `gap_noConeCover` cortado (nota, seção 21)

Rodada autônoma. O caso "perfil estável" da seção 20 foi formalizado por um caminho mais curto que
o plano: sem cone geral `K_θ`, com uma alternativa de quatro funcionais.

- Novo `HolmstromProofs/H79R1Stable.lean`, com 20 lemas [verificado com `#print axioms`, sem
  `sorryAx`]:
  - `four_alternative`, `aux_four_alternative`: Gordan com quatro funcionais;
  - `lcs_expand`: expansão com sinal da perturbação, por concavidade e continuidade uniforme de
    `U'`, sem valor médio;
  - `lcs_delta_le`, `lcs_far_excluded`, `lcs_dominates_caseA`: exclusão das ações distantes ao
    longo de direções com `∫ η q/U'(s) < 0`, e R1 no caso A;
  - `lcs_certificate_cases`, `lcs_borch_dominates_or_spanned`: leitura do certificado; o Borch
    global fecha pelo caso C sob perfil estável, salvo perfil gerado;
  - `lcs_dominates_of_notSpanned`: perfil estável não gerado dá R1;
  - `lcs_spanned_payoffOnly`: com `q = φ(x) f_a`, o resíduo é uma regra de Borch modificada.
- Hipóteses de caso novas, sinalizadas (entram só em `by_cases`): `TemptationProfileStable`,
  `StableCertificate` e `StableProfileSpanned`.
- Árvore: `gap_noConeCover` agora é provado por casos. Um perfil estável não gerado fecha; senão,
  vai para a nova folha `gap_stableSpanned`, com a hipótese extra "todo perfil estável é gerado".
- Folhas com `sorry`: `gap_stableSpanned`, `gap_routeIDegenerate` e `gap_noRouteE`.
- Novo corolário sem `sorry`, proposta alternativa:
  `valuable_of_informative_of_routeFacts_of_stableProfile` (`RouteE`, `RouteI` e um perfil estável
  não gerado).
- `Checks.lean`: 15 asserções de dependência passam [verificado].
  - Os corolários com as rotas dependem de `gap_stableSpanned`.
  - `gap_noConeCover` usa `lcs_dominates_of_notSpanned`.
  - O corolário novo não depende de `gap_stableSpanned`.
- `lake build` passa (8602 jobs).
- **Não feito:**
  - tentação errante e tentação alinhada continuam abertas;
  - os sinais dos coeficientes não ficaram registrados em `StableProfileSpanned`;
  - não há exemplo concreto que satisfaça `TemptationProfileStable` com um perfil não gerado;
  - nenhum contraexemplo.

## 2026-12-18 00:09 — Tentação limitada pela folga; `gap_stableSpanned` cortado (nota, seção 22)

- Novo `HolmstromProofs/H79R1Slack.lean`, sem `sorry` [verificado com `#print axioms`].
  - `TemptationSlackBounded`, hipótese de caso sinalizada: em cada faixa, a tentação integrada
    das ações altas é `O(EU_s(a) − EU_s(b))`.
  - `temptationSlackBounded_of_integrated`: a tentação integrada limitada implica a condição.
  - `lct_far_excluded`: toda direção limitada exclui as ações distantes.
  - `lct_dominates`: R1 pela tricotomia da referência.
- Árvore: `gap_stableSpanned` agora é provado por casos. Com a condição, fecha por
  `lct_dominates`; sem ela, vai para a nova folha `gap_temptationOutrunsSlack`.
- Folhas com `sorry`: `gap_temptationOutrunsSlack`, `gap_routeIDegenerate` e `gap_noRouteE`.
- Novo corolário sem `sorry`, proposta alternativa:
  `valuable_of_informative_of_routeFacts_of_slack`.
- O passo 1 da seção 21.6 (folga proporcional a `T(b)`) é um caso particular e saiu do resíduo.
- `lake build` passa (8603 jobs). `Checks.lean`: 18 asserções de dependência passam
  [verificado].
- **Não feito:** a combinação de perfil estável com resto da ordem da folga (nota, seção 22.6);
  o exemplo multiplicativo da seção 22.2 só no papel.

## 2026-12-18 00:22 — Perfil estável com resto da ordem da folga (nota, seção 23)

- `TemptationProfileStable` (definição nossa) passou a pedir `∫ |r_b| ≤ C₀·(EU_s(a) − EU_s(b))`
  em vez de `∫ |r_b| ≤ C₀`. A versão antiga virou `TemptationProfileStableBounded` e implica a
  nova (`temptationProfileStable_of_bounded`) [verificado].
- `lcs_far_excluded` refeito com a folga da própria ação [verificado].
  `lcs_integratedTemptationBounded_of_zero` virou `lcs_temptationSlackBounded_of_zero`.
- A folha `gap_temptationOutrunsSlack` ficou menor: a hipótese "todo perfil estável é gerado"
  vale para mais perfis.
- `lake build` passa (8603 jobs). `Checks.lean`: 18 asserções passam [verificado].

## 2026-12-18 01:09 — Mover a ação sem Borch; `gap_temptationOutrunsSlack` cortado (nota, seção 24)

- `StableProfileSpanned` (definição nossa) passou a guardar os sinais do certificado:
  `γ₁ ≥ 0 ≥ γ₃` sem Borch, ou `γ₂ ≥ 0` e `γ₃ = 0` com Borch [verificado].
- Novo `HolmstromProofs/H79R1Move.lean`, sem `sorry` [verificado com `#print axioms`].
  - `lcm_dominates_move`: o caso C da referência sem Borch. Uma direção com `ℓ₁ = 0`, `ℓ₂ = ±1` e
    `ℓ₃ < ±R·c`, `ℓ₃ < ±R·B` move a ação e dá R1.
  - `lcm_direction_or_certificate`: alternativa de quatro funcionais para a direção que move a
    ação.
  - `lcm_rep_unique`: sem Borch, a representação de `q/U'(s)` é única nos coeficientes de
    `f_a' + κ f_a` e `mrs·f_a`.
  - `StableProfileKnife`, definição de caso sinalizada (fio da navalha), e
    `lcm_dominates_or_knife`, `lcm_dominates_of_notKnife`.
- Árvore: `gap_temptationOutrunsSlack` agora é provado por casos. Um perfil estável que não é fio
  da navalha fecha movendo a ação; senão, vai para a nova folha `gap_knifeEdge`.
- Folhas com `sorry`: `gap_knifeEdge`, `gap_routeIDegenerate` e `gap_noRouteE`.
- Novo corolário sem `sorry`, proposta alternativa:
  `valuable_of_informative_of_routeFacts_of_notKnife` (contém `…_of_stableProfile`).
- `lake build` passa (8604 jobs). `Checks.lean`: 21 asserções passam [verificado].
- Análise no papel (nota, seções 24.6 e 24.7, não verificada em Lean): o fio da navalha é exato
  para o método de primeira ordem; uma ordem de Arrow–Pratt nas ações altas (válida nos modelos
  separáveis) eliminaria o erro `ε` e fecharia o caso `q/U'(s) = γ₁ f_a`.

## 2026-12-18 01:20 — Leitura de KKT do fio da navalha (nota, seção 24.8) [hipótese]

- No papel, pelo lema de Farkas: não há dominação de primeira ordem se e só se
  `ν·q/U'(s) = λ f_a + μ (f_a' + κ f_a) − mrs·f_a` com `λ, ν ≥ 0` e `μ = R/(2k₀)`. Com `ν > 0`,
  isso é exatamente o fio da navalha com `γ₃ < 0` e `γ₂ = R·|γ₃|/(2k₀)`.
- Leitura: o contrato `s(x)` satisfaz as condições de primeira ordem do problema com `(x, y)`
  quando há uma restrição de incentivo ativa contra ações arbitrariamente altas. Ali `y` tem
  valor zero em primeira ordem. É o candidato a contraexemplo de R1 na versão formal; **nenhum
  modelo foi construído**.
- Resumo do topo da nota atualizado para a seção 24.

## 2026-12-18 ~01:40 — Aversão ao risco ordenada; `gap_knifeEdge` cortado (horário aproximado)

- Novo `HolmstromProofs/H79R1Ordered.lean`, sem `sorry` (compilado; `#print axioms` **não**
  rodado nesta rodada).
  - `RiskAversionOrderedAbove`, hipótese de caso sinalizada: ordem de Arrow–Pratt nas ações acima
    de `a`. `riskAversionOrderedAbove_of_separable` mostra que vale para utilidade separável.
  - `lco_delta_le` e `lco_far_excluded`: com a ordem, `∫ η·q/U'(s) ≤ 0` (não estrito) já exclui
    as ações distantes.
  - `lco_move_direction` e `lco_dominates_flat`: um perfil estável plano (`q/U'(s) = γ₁ f_a`)
    fecha R1 movendo a ação.
- Árvore: `gap_knifeEdge` agora é provado por casos. Nova folha: `gap_knifeEdgeCore`.
- Novo corolário sem `sorry`: `valuable_of_informative_of_routeFacts_of_orderedFlat`.
- `lake build` passa (8605 jobs) [verificado].
- **Não feito (limite de uso):** atualizar `Checks.lean` com os lemas novos, o README e a nota.

## 2026-12-18 05:27 — Modelo candidato do fio da navalha confrontado com a referência (nota, seção 25)

- Outro modelo (Neon) propôs um contraexemplo explícito para o resíduo da seção 24.8: quatro
  estados e `H(w, b) = α(b)·2√w − V(b)`, com `α(b) → ∞` mais rápido que `b²`.
- **Conferido** (papel + numérico): a identidade de KKT, os números do modelo, os quatro passos
  da prova global de otimalidade de Pareto e o script de teste.
- **Não refuta a referência** [verificado contra as definições do `formal-economics`]. Viola:
  - `MarginalDisutilityPos`, em `b < 0` e em `b > 2`;
  - `InFootnote21Class`, porque (16) vale em `b ≥ 2`;
  - `AgentRiskAverse`, porque `√` não está definida em todo `ℝ`.
  O pedido enviado omitia `H_b < 0` e a nota 21: erro nosso.
- **Lema no papel** (seção 25.4): na família `H = α(b)u(w) − V(b)` com resultados finitos,
  `MarginalDisutilityPos` limita a razão tentação/folga. Esse mecanismo não refuta R1.
- **Em aberto** (seção 25.5): uma `H` geral que fique íngreme em salários baixos nas ações altas.
  Pelo KKT, o escore teria de ser constante em `y` nos estados de `x` alto.

## 2026-12-18 05:47 — Distribuições distantes pouco atraentes; `gap_knifeEdgeCore` cortado (nota, seção 26)

- **Ideia:** com `MarginalDisutilityPos`, `H(w, b) ≤ H(w, B)` para `b ≥ B`. Então o ganho real de uma
  ação distante sob qualquer contrato é limitado pela utilidade fixa `H(·, B)`, sem passar pela
  derivada `∂H/∂w (s, b)`, que pode explodir.
- **Novo `HolmstromProofs/H79R1FarDist.lean`**, sem `sorry`:
  - `FarDistributionUnattractive` (sinalizada): há `B ≥ a` e `κ > 0` com
    `∫ H(s, B)·f_b ≤ EU_s(a) − κ` para todo `b ≥ B`;
  - `lcd_pointwise_le` e `lcd_far_excluded`: exclusão das ações distantes em toda direção;
  - `lcd_dominates`: R1 com as rotas.
- **Árvore:** `gap_knifeEdgeCore` agora é provado por casos. Nova folha:
  `gap_farDistributionAttractive`.
- **Novo corolário sem `sorry`:** `valuable_of_informative_of_routeFacts_of_farDist`.
- **`Checks.lean` atualizado**, incluindo os 7 lemas de `H79R1Ordered.lean`, que estavam pendentes
  desde ~01:40, e 6 asserts novos.
- **Verificado:** `lake build` passa (8606 jobs). Os `#print axioms` mostram que os lemas novos usam
  só `propext`, `Classical.choice` e `Quot.sound`. Os 27 asserts de dependência passam.
- README e nota (seção 26) atualizados.

## 2026-12-18 07:28 — Limite `H_∞`, literatura e fio da navalha local (nota, seção 27; numérico)

- **Dicotomia `H_∞` (Neon):**
  - o caso "finito abaixo de `c`" já é `CliffAtOrBelowMinPay`;
  - o caso "`s` limitado e acima do penhasco" já é `SafeInformativeBand`;
  - por Dini, só sobra a borda.
  - No resíduo, o pagamento encosta no penhasco ou `s` é ilimitado.
- **Literatura:** Chaigneau, Edmans e Gottlieb (*Games and Economic Behavior*, 2019) mostram que um
  sinal informativo pode não ter valor quando dois ICs ativos têm o mesmo preço-sombra, e que isso
  não é genérico. Com a folga `δ₀`, o segundo IC só pode estar no infinito: é o nosso resíduo.
- **Duas paredes:** com massa de penhasco nas duas células `y`, o espalhamento de Holmström tem ganho
  distante real `O(1/ln(1/Δ))`, embora a cota tangente exploda, e R1 vale. Um contraexemplo precisa
  da parede numa célula só.
- **Fio da navalha local:** existe numericamente (`notas/h79r1_knife_local.py`). Em 4 calibrações, o
  contrato só-x é ótimo no problema relaxado com `y`: `y` tem valor local zero.
- **Em aberto:**
  - a otimalidade global (incluindo a região que fura a parede);
  - as hipóteses técnicas num modelo completo;
  - a formalização.
- **Balanço:** R1, como está formalizado, provavelmente é falso, mas só de forma não genérica.

## 2026-12-18 08:06 — Teste global do fio da navalha: a fuga `R_y` (nota, seção 28; numérico)

- **Modelo de três resultados** (`notas/h79r1_knife3.py`): as ações distantes levam a massa de `0` para
  um resultado de produto baixo. Há uma só parede, porque a massa de `(0,0)` some em ordem
  superexponencial.
- **O fio local fecha e o só-x global também:**
  - `β = 0,316`, Hessiana negativa, parede ativa e real (margem distante `0,050`);
  - a força bruta só-x e os programas convexos não superam `Π*`.
- **Mas `y` melhora em `+0,025`:**
  - a melhora abandona a parede (`σ(0,1) > w₀`) e contém as ações distantes baixando os salários
    nos resultados bons;
  - a força bruta, os programas convexos e a família densa de primeira ordem concordam.
  - **Não é contraexemplo.**
- **Mecanismo:** a restrição distante não vê o pagamento no resultado `0`. A divisão `y` dá incentivo
  local sem custo diante dela, e a divisão `x₁`/`M` também, quando as proporções marginais e as do
  infinito diferem.
- **Identidade do fio (KKT):** `β = ω/(μ p)`.
- **Ressalva na 27.3:** "duas paredes não bastam" vale só para a forma do penhasco do Neon.
- **Próximo:** dois resultados (proporções alinhadas), com `R_x` inviável perto do ótimo e `β`
  pequeno (`notas/h79r1_knife2o.py`, em andamento).

## 2026-12-18 08:54 — Contraexemplo numérico a R1 (nota, seções 28.4 a 28.6; numérico)

- **Dois resultados sem piso falham** (seção 28.4): `y` implementa uma ação distante (`b* ≈ 18`)
  quase pelo custo de primeiro-melhor, porque a massa de `(0,0)` some mais depressa que `P₀`.
- **Por quê, no papel** (seção 28.5):
  - na família da parede, `Π_y'(0) = A₀ − Bθ`, com `A₀ = P_X'·(X − (s_X − w₀))`, `B > 0` e
    `θ ∈ (0, 1)`;
  - o fio força `X > s_X − w₀`, e com a parede real (`s_X > w_far`) a fuga distante vence por
    mais de `s_X − w_far`;
  - com duas paredes o fio pede `β = 0`.
- **O piso salarial salva o modelo** (seção 28.6):
  - `InClass` também restringe o `σ` que domina;
  - com `c = w₀ − 0,01` e a célula `(0,0)` rara (`r₀ = 0,05`), a fuga fica bloqueada.
- **Testes globais:**
  - força bruta (81, 121 e 201 salários), programas convexos por ação e 300 reinícios de
    Nelder–Mead: nada supera `Π*`;
  - o `+3·10⁻⁶` da grade fina é artefato: com melhor resposta contínua, `−1,5·10⁻⁴`;
  - robusto em sete combinações de `r₀` e `cf`.
- **Hipóteses:** as de `valuable_of_informative` foram conferidas no papel. O modelo cai, no papel, em
  `gap_farDistributionAttractive`.
- **Conclusão:** R1, como está formalizado, é falso de forma não genérica (numérico, não está em Lean).
  As versões com hipótese extra provadas sem `sorry` continuam valendo.
- **Script novo:** `notas/h79r1_knife2o_check.py` (reavaliação contínua e reinícios). README atualizado.

## 2026-12-18 09:07 — R1 corrigido, versão oficial (provado em Lean, sem `sorry`)

- **Decisão:** com R1 numericamente falso, a versão oficial do projeto passa a ser o R1 corrigido
  (proposta alternativa sinalizada). Nenhuma definição da referência foi alterada.
- **`valuable_of_informative_corrected`** (`HolmstromProofs/H79R1.lean`):
  - hipóteses: as da referência (sem `hunique`), mais `RouteEIWitness s a` e
    `FarDistributionUnattractive s a`;
  - prova: as rotas vêm de `routeE_routeI_of_pay`, e o resto é
    `valuable_of_informative_of_routeFacts_of_farDist`.
- **`valuable_of_informative_corrected_of_boundedPayoff`:** com payoff limitado, a única hipótese
  extra é `FarDistributionUnattractive`.
- **Verificação** [verificado com `lake build`]:
  - `lake build` sem erros; os únicos `sorry` são as três folhas abertas já conhecidas;
  - em `Checks.lean`, os dois teoremas usam só `propext`, `Classical.choice` e `Quot.sound`;
  - `#assert_not_depends` confirma: nem `sorryAx`, nem `gap_farDistributionAttractive`,
    `gap_routeIDegenerate` ou `gap_noRouteE`;
  - controle: o `valuable_of_informative` da referência depende de `sorryAx`.
- **Documentação:** README (nova seção "Resultado de R1" e duas linhas na tabela da etapa 3), nota
  (seção 29) e cabeçalho de `Checks.lean`.

## 2026-12-18 09:13 — Conclusão em linguagem simples no topo do README

- Nova seção "Conclusão sobre R1, em resumo": o que R1 diz, por que é falso num caso raro
  (numérico), e a versão corrigida provada em Lean, com as duas hipóteses a mais.
- O push do branch está pendente: a regra `deny` de `git push` em `.claude/settings.local.json`
  bloqueia, e ela só pode ser mudada pelo usuário.

## 2026-12-18 09:47 — H79-P3: novo branch e P3 corrigido (provado em Lean, sem `sorry`)

- **Branch:** `holmstrom-p3`, criado a partir de `holmstrom-r1`.
- **Mapa do `sorry`:** o único `sorry` do P3 na referência é
  `aux_gen_ce_integrable_residual_unconfined`. Ele está na direção "não informativo ⇒ sem valor":
  a integrabilidade da utilidade do principal sob a regra de equivalente-certeza `t` na ação `a'`,
  quando `G(x − c)·f(·, a')` não é integrável. A referência fecha os outros ramos: utilidade
  limitada com subnível compacto, `A` compacto, ações distantes contidas ou com folga, e as duas
  implementações pesadas.
- **`HolmstromProofs/H79P3.lean`** [verificado com `lake build`]:
  - `PrincipalTopLight`: `G(x − c)·f(·, b)` integrável em toda ação;
  - `valuable_iff_informative_of_topLight`: as hipóteses da referência mais `PrincipalTopLight`
    ⇒ P3; prova pelo ramo `aux_gen_G_rule_integrable_of_top`, sem passar pelo resíduo;
  - `valuable_iff_informative_of_boundedPayoff`: o mesmo com payoff limitado.
- **`Checks.lean`:** só `propext`, `Classical.choice` e `Quot.sound`; nem `sorryAx` nem o resíduo.
  Controle: o P3 da referência depende dos dois.
- **Próximo passo:** testar no papel se o resíduo (cauda pesada) é verdadeiro.

## 2026-12-18 09:49 — H79-P3: o resíduo no papel (nota nova `notas/H79P3-residuo.md`)

- **Mapa:** a árvore de casos de `aux_gen_ce_integrable` está numa tabela, com o lemma que fecha cada
  ramo [lido no código].
- **Exemplo** [papel]: a regra de equivalente-certeza pode perder a integrabilidade. Com `U = ln`,
  `G(z) = z`, densidade `~x⁻²` e uma loteria em `y` com `p(x) = 1/(ln x)²`, o principal é
  integrável sob `σ`, mas não sob `t`, porque `x − t ≈ x/ln x`.
- **Consequência:** o resíduo só pode ser provado por contradição com o second-best. Ele vale por
  vacuidade se P3 vale nesse ramo; caso contrário, há um sinal não informativo com valor.
- **Plano:**
  - (a) truncamento com bônus num conjunto intermediário;
  - (b) configuração candidata a contraexemplo: ações distantes com cauda mais pesada, `U`
    ilimitada, `V` limitado e IC "no infinito" ativo.

## 2026-12-18 10:05 — H79-R4-P-conc: novo branch e R4 corrigido (provado em Lean, sem `sorry`)

- **Branch:** `holmstrom-r4`, criado a partir de `holmstrom-p3`.
- **Mapa** [lido no código]: o único `sorry` do R4 na referência é
  `aux_r4_ce_integrable_residual_unconfined`, gêmeo do resíduo do P3. A direção "não informativo
  dado `y₁` ⇒ sem valor" troca `σ(x, y₁, y₂)` pela regra de equivalente-certeza `t(x, y₁)`.
- **`HolmstromProofs/H79R4.lean`** [verificado com `lake build`, compilou de primeira]:
  - `valuable_given_iff_informative_given_of_topLight`: as hipóteses da referência mais
    `PrincipalTopLight` ⇒ R4; prova pelo ramo `aux_r4_G_rule_integrable_of_top`;
  - `valuable_given_iff_informative_given_of_boundedPayoff`: o mesmo com payoff limitado.
- **`Checks.lean`:** nem `sorryAx` nem o resíduo. Controle: o R4 da referência depende dos dois.
- **Placar de Holmström** (versões corrigidas, provadas sem `sorry`): R1, P3 e R4-P-conc. Falta o
  R3-conc (contrato dicotômico), que a referência não prova em nenhum regime.
