# leanconomics — itens em aberto de Holmström (1979)

Repositório de testes para tentar achar alguma descoberta em Economia com Lean.

Trabalho sobre os quatro resultados ainda abertos (`STATED`) de Holmström (1979),
*"Moral Hazard and Observability"*, *Bell Journal of Economics* 10(1), formalizados no módulo
`Papers.Holmstrom1979` do projeto de referência
[`formal-economics`](https://github.com/formal-economics/formal-economics).

- A referência é usada **somente para leitura**, como dependência Lake local (`../formal-economics`).
  Nada nela é editado. As definições são importadas, não copiadas.
- O registro cronológico do trabalho, com data e hora, está em [PROGRESSO.md](PROGRESSO.md).

## Conclusão sobre R1, em resumo (18/12)

**O que R1 diz.** No modelo de Holmström (1979) em que a utilidade do agente mistura salário e esforço
de forma não separável, R1 afirma: se um sinal extra `y` é informativo sobre o esforço, sempre existe
um contrato que usa `y` e deixa os dois lados estritamente melhores.

**Do jeito que está formalizado, R1 é falso, mas num caso raro.** Há um modelo concreto com:

- dois resultados possíveis;
- um "penhasco" na utilidade: com esforço alto, receber abaixo de certo salário é desastroso;
- um piso salarial logo abaixo do penhasco;
- um parâmetro ajustado num ponto exato, o "fio da navalha".

Nesse modelo `y` é informativo e não vale nada: nenhum contrato com `y` melhora o contrato atual.
O mecanismo é o de Chaigneau, Edmans e Gottlieb (2019): duas restrições de incentivo estão ativas
com o mesmo peso, uma delas para as ações muito altas. Usar `y` alivia uma e aperta a outra na mesma
medida.

**Ressalva:** o contraexemplo é evidência **numérica** (força bruta, otimização, centenas de reinícios,
robustez), não prova em Lean. Mexer um pouco em qualquer parâmetro faz `y` voltar a ter valor.

**A versão corrigida está provada em Lean, sem `sorry`:** `valuable_of_informative_corrected`. O Lean
confere que ela usa só os axiomas padrão. A diferença em relação ao original são duas hipóteses a
mais:

- **`RouteEIWitness` (técnica):** vale, por exemplo, quando o payoff é limitado, o caso do próprio
  Holmström.
- **`FarDistributionUnattractive` (a que importa):** a partir de algum esforço, os resultados das ações
  muito altas não compensam para o agente. É exatamente o que falha no contraexemplo.

A versão corrigida também dispensa a hipótese `hunique`, que a prova não usa. Com payoff limitado
sobra só a segunda hipótese (`valuable_of_informative_corrected_of_boundedPayoff`).

**Em uma frase:** o R1 original falha num caso raro, e o R1 com uma hipótese econômica a mais está
provado no Lean.

## Resultado de R1 (Remarks (1), p. 86) — estado em 18/12

**R1 como está formalizado é falso**, de forma não genérica. O contraexemplo é numérico e não está
formalizado (nota, seção 28.6).

**R1 corrigido, provado em Lean sem `sorry`** (proposta alternativa, sinalizada):
`HolmstromProofs.H79R1.valuable_of_informative_corrected` (`HolmstromProofs/H79R1.lean`).

- **Hipóteses:** todas as da referência, menos `hunique`, que esta prova não usa, e mais duas:
  1. **`RouteEIWitness s a`:** o payoff é limitado (o próprio regime da referência), ou vale uma das
     três alternativas para payoff ilimitado (razão de verossimilhança localmente limitada, utilidade
     limitada perto de `a`, cauda superior da utilidade uniformemente integrável; as duas últimas
     com o principal integrável).
  2. **`FarDistributionUnattractive s a`:** existem uma ação `B ≥ a` e `κ > 0` tais que, em toda ação
     `b ≥ B`, `∫ H(s, B)·f_b ≤ EU_s(a) − κ`. Em palavras: as distribuições de resultado das ações
     distantes, avaliadas com a utilidade de uma ação fixa, são piores para o agente que ficar em `a`.
- **Conclusão:** a mesma da referência, isto é, algum `(σ, a')` domina `(s, a)` estritamente no
  sentido de Pareto.
- **Versão com payoff limitado:** `valuable_of_informative_corrected_of_boundedPayoff`. Nela a
  hipótese extra é só `FarDistributionUnattractive`.
- **Axiomas** (`HolmstromProofs/Checks.lean`): só `propext`, `Classical.choice` e `Quot.sound`. Uma
  checagem automática confirma que os dois teoremas não dependem de `sorryAx` nem de nenhuma folha
  aberta.

**Por que a hipótese 2 é necessária.** O contraexemplo da seção 28.6 tem:

- dois resultados;
- um penhasco na utilidade do agente;
- um piso salarial logo abaixo do penhasco;
- o IC "no infinito" ativo.

Nele o sinal é informativo e não tem valor (o caso de Chaigneau, Edmans e Gottlieb, 2019).
`FarDistributionUnattractive` falha exatamente lá. A hipótese 1 só fornece as rotas técnicas e vale
no regime limitado da referência.

## H79-P3 (Proposition 3, p. 84) — estado em 18/12

**O que P3 diz:** com o sinal `y` observável, existe um contrato `s(x, y)` que domina estritamente
(Pareto) o second-best `s(x)` **se e somente se** `y` é informativo.

**Na referência:** está provado, menos um `sorry`, em `aux_gen_ce_integrable_residual_unconfined`
(`CertaintyEquivalentRule.lean`). Ele fica na direção "não informativo ⇒ sem valor":

- dado um contrato `σ` que domina, a referência troca `σ` pela regra de equivalente-certeza `t(x)`;
- `t` dá ao agente o mesmo e ao principal pelo menos o mesmo, e contradiz o second-best;
- falta provar que a utilidade do principal sob `t` é integrável quando a cauda do payoff é pesada.

**P3 corrigido, provado em Lean sem `sorry`** (proposta alternativa, sinalizada;
`HolmstromProofs/H79P3.lean`):

| Declaração | Enunciado | Status |
|---|---|---|
| `PrincipalTopLight` | `G(x − c)·f(·, b)` integrável em toda ação `b`: cauda superior leve para o principal | definição |
| `principalTopLight_of_boundedPayoff` | payoff limitado (`\|x\| ≤ X` q.c.) ⇒ `PrincipalTopLight` | provada |
| `not_dominates_of_noninformative_of_topLight` | com `PrincipalTopLight`, sinal não informativo não tem valor | provada |
| `valuable_iff_informative_of_topLight` | **P3 corrigido:** todas as hipóteses da referência **mais** `PrincipalTopLight` ⇒ "tem valor ⇔ é informativo" | **provada, sem `sorry`** |
| `valuable_iff_informative_of_boundedPayoff` | o mesmo com payoff limitado no lugar de `PrincipalTopLight` | **provada, sem `sorry`** |

`Checks.lean` confirma:

- os teoremas usam só `propext`, `Classical.choice` e `Quot.sound`;
- não dependem de `sorryAx` nem do resíduo `aux_gen_ce_integrable_residual_unconfined`;
- controle: o P3 da referência depende do resíduo e de `sorryAx`.

**Ainda aberto:** o resíduo em si, isto é, o P3 com cauda pesada. A análise no papel está em
[notas/H79P3-residuo.md](notas/H79P3-residuo.md). Um exemplo mostra que a regra de
equivalente-certeza pode perder a integrabilidade. Por isso o resíduo só se prova por contradição
com o second-best. Se ele falhar, há um sinal não informativo com valor.

## H79-R4-P-conc (Remarks (4), p. 86) — estado em 18/12

**O que R4 diz:** é o P3 para um sinal **adicional**. Se o principal já observa `y₁`, um segundo
sinal `y₂` tem valor **se e somente se** é informativo dado `y₁`.

**Na referência:** está provado, menos um `sorry`, em `aux_r4_ce_integrable_residual_unconfined`
(`AdditionalSignalCertaintyEquivalent.lean`). É o gêmeo do resíduo do P3: a regra de
equivalente-certeza `t(x, y₁)` precisa dar ao principal uma utilidade integrável quando a cauda é
pesada.

**R4 corrigido, provado em Lean sem `sorry`** (proposta alternativa, sinalizada;
`HolmstromProofs/H79R4.lean`, branch `holmstrom-r4`):

| Declaração | Enunciado | Status |
|---|---|---|
| `not_dominates_given_of_noninformativeGiven_of_topLight` | com `PrincipalTopLight`, um `y₂` não informativo dado `y₁` não tem valor | provada |
| `valuable_given_iff_informative_given_of_topLight` | **R4 corrigido:** todas as hipóteses da referência **mais** `PrincipalTopLight` ⇒ "`y₂` tem valor ⇔ é informativo dado `y₁`" | **provada, sem `sorry`** |
| `valuable_given_iff_informative_given_of_boundedPayoff` | o mesmo com payoff limitado | **provada, sem `sorry`** |

`PrincipalTopLight` e `principalTopLight_of_boundedPayoff` são os do P3. `Checks.lean` confirma:

- os teoremas não dependem de `sorryAx` nem do resíduo `aux_r4_ce_integrable_residual_unconfined`;
- controle: o R4 da referência depende do resíduo e de `sorryAx`.

**Ainda aberto:** o caso de cauda pesada, o mesmo do P3 (nota `notas/H79P3-residuo.md`).

## Estrutura

| Arquivo | Conteúdo |
|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.31.0`, a mesma versão da referência |
| `lakefile.toml` | pacote `leanconomics`, que requer `FormalEconomics` em `../formal-economics`; o Mathlib `v4.31.0` vem por transitividade |
| `HolmstromProofs.lean` | raiz da biblioteca |
| `HolmstromProofs/H79R1.lean` | ataque ao `H79-R1`: reduções provadas, enunciado completo e a dívida em lemas nomeados |
| `HolmstromProofs/H79R1RouteF.lean` | modelo concreto que mostra que a rota `RouteF` não decorre das hipóteses sobre `H` |
| `HolmstromProofs/Concave.lean` | lemas de análise real: função com `φ'' < 0` fica abaixo da tangente |
| `HolmstromProofs/H79R1Cliff.lean` | caso "penhasco em `c` ou abaixo" de `gap_farActions`, provado; inclui cópias adaptadas de lemas da referência (duplicação sinalizada) |
| `HolmstromProofs/H79R1Band.lean` | penhasco acima de `c`: R1 quando o sinal é informativo numa faixa de pagamentos onde `∂H/∂w` é limitada; provado |
| `HolmstromProofs/H79R1HighAction.lean` | sem faixa segura: R1 quando alguma ação alta é pior que `EU_s(a)` em todo pagamento até o teto de `s`; provado, cobre o exemplo inteiro |
| `HolmstromProofs/H79R1CliffModel.lean` | utilidade com penhasco acima de `c` e limite finito acima dele: lado da utilidade do resíduo; provado |
| `HolmstromProofs/H79R1ConeCover.lean` | colagem: uma sequência de conjuntos com tentação em cone limitada e interseção nula dá `Eq16At a`, que contradiz `no16`; fecha o ramo do escore de `gap_noConeFirstBest` sob cobertura (nota, seção 16.10). A cobertura vale se `H(·, b)` é não decrescente nas ações altas e a razão de tentação `|H_w(s, b)|·f_b / f_a` tem um majorante mensurável (`coneFilterCovers_of_majorant`, `false_of_majorant`; nota, seção 16.12); provado |
| `HolmstromProofs/H79R1NormalModel.lean` | exemplo: família normal de locação (`f_b = φ(x − b)`) com a utilidade do penhasco (`clH`), `A = (1, ∞)`, `G = id`. Em todo modelo com esses campos valem `PayoffUINear a`, `H_w ≥ 0`, `TemptationRatioMajorized s a` (todo `s` mensurável), `R > 0` (todo contrato constante) e `Density`; `nmModel` (com `Y = Unit`) junta as três hipóteses extras de `valuable_of_informative_of_payoffUI_of_majorant`, para todo `s` mensurável (`nmModel_majorantBranch`). Não mostra as hipóteses da referência (segundo ótimo etc.); nota, seções 16.14 e 16.15 | provado |
| `HolmstromProofs/H79R1RouteFacts.lean` | o que significa a falha das rotas: a utilidade do agente é integrável numa vizinhança furada de `a` só pelas duas cotas quadráticas (`agentIntegrable_near_of_quad`), e `RouteI` falha exatamente com `R = 0`, utilidade do principal `0` em `a` e não integrabilidade em ações acumulando em `a` (`not_routeI_iff`); sob `DiffUnderIntegralAt` e a viabilidade, `RouteI` equivale a `PrincipalIntegrableNear` (`routeI_iff_principalIntegrableNear`, 17/12 10:56); nota, seções 17 e 19.1; provado |
| `HolmstromProofs/H79R1EscapeModel.lean` | exemplo separador (17/12 10:56): payoff em `(0, ∞)` com densidade `(1 − τ)e^{−x} + τ²e^{−τx}`, `τ = (b − 2)²`, `H = clH`, `G(z) = −e^{−z}`, contrato `s ≡ 2`. Prova juntos `¬ PayoffUINear 2`, `RouteE`, `RouteI`, `H_w ≥ 0`, `TemptationRatioMajorized` e a terceira testemunha (`esModel_routeFactsMajorantBranch`). Não prova as hipóteses da referência (com contrato constante faltam o segundo ótimo e as cotas quadráticas; `F_a ≤ 0` falha); nota, seção 19.3; provado |
| `HolmstromProofs/H79R1ConeRZero.lean` | o subcaso `R = 0` sob cobertura: cada `Z` do filtro dá escore função de `x` ou primeiro ótimo fora de `Z` (`noCone_score_or_firstBest`); ao longo de uma cobertura, um dos dois vale em toda a cauda, o que dá `Eq16At a` (contra `no16`) ou Borch global e então `R > 0` por `R_pos` (`false_of_coneFilterCovers_of_RZero`). `false_of_coneFilterCovers_all` e `false_of_majorant_all` valem para qualquer sinal de `R`; nota, seção 16.15; provado |
| `HolmstromProofs/H79R1ConeFilter.lean` | estrutura de filtro dos conjuntos com tentação em cone limitada; provado |
| `HolmstromProofs/H79R1ConeC.lean` | caso C da referência (primeiro ótimo) fora de `Z`; provado |
| `HolmstromProofs/H79R1ConeFar.lean` | ações distantes excluídas para perturbações que só baixam o pagamento em `Z`; provado |
| `HolmstromProofs/H79R1Cone.lean` | alternativa em cone (Farkas em dimensão finita) para perturbações de sinal restrito; parte abstrata provada |
| `HolmstromProofs/H79R1Temptation.lean` | resíduo: ações distantes excluídas por cota na utilidade marginal integrada no contrato; provado |
| `HolmstromProofs/H79R1Unbounded.lean` | payoff ilimitado: `RouteE` e `RouteI` a partir de razão de verossimilhança limitada ou de utilidade limitada com principal integrável; provado |
| `HolmstromProofs/H79R1BelowCliff.lean` | ações altas excluídas por massa abaixo do penhasco (generaliza o teto pouco atraente); provado, e o modelo do penhasco satisfaz a condição |
| `HolmstromProofs/H79P3.lean` | ataque ao `H79-P3`: P3 corrigido com cauda leve do principal (`PrincipalTopLight`) e com payoff limitado; provado, sem `sorry` |
| `HolmstromProofs/H79R4.lean` | ataque ao `H79-R4-P-conc` (sinal adicional): R4 corrigido com cauda leve do principal e com payoff limitado; provado, sem `sorry` |
| `notas/H79P3-residuo.md` | o resíduo do P3 (e do R4) no papel: mapa dos casos, exemplo em que a regra de equivalente-certeza perde a integrabilidade, plano de ataque |
| `HolmstromProofs/H79R1FarActions.lean` | análise do caso `gap_farActions`: lema do envelope e caracterização de `¬RouteF` |
| `notas/H79R1-gap-farActions.md` | nota matemática do caso `gap_farActions` (o que está provado e o que é esboço) |
| `HolmstromProofs/Checks.lean` | `#print axioms` (fora do build padrão) |

## Como compilar

Pré-requisitos: `elan` instalado e `formal-economics` clonado como pasta irmã deste repositório.

```powershell
git clone https://github.com/formal-economics/formal-economics.git ../formal-economics
```

```powershell
lake update
```

```powershell
lake exe cache get
```

```powershell
lake build
```

```powershell
lake env lean HolmstromProofs/Checks.lean
```

- `lake update` resolve as dependências e gera o `lake-manifest.json`.
- `lake exe cache get` baixa o Mathlib já compilado.
- O `lake build` compila os módulos `Papers.Holmstrom1979.*` de que precisamos. Os artefatos
  desses módulos ficam em `../formal-economics/.lake/`, que é pasta de build e não código-fonte.

## Etapa 1 — Os quatro itens

Os IDs são os do ledger da referência. O "companion" é a versão corrigida, com hipóteses
extras, ao lado do registro literal do artigo (`-book`, ou `H79-R3` / `H79-R4-P`).

| Item | O que o companion afirma | Hipóteses além do artigo | O que já existe | O que bloqueia |
|---|---|---|---|---|
| **H79-P3** `SignalModel.valuable_iff_informative` | Com o sinal `y` observável, existe contrato `s(x,y)` que domina estritamente (Pareto) o second-best `s(x)` **se e somente se** `y` é informativo, isto é, (17) é falsa | 9 acrescentadas (`hband`, `hG`, `hA`, `hU`, `hsep`, `hquad`, `hquadlb`, `hreg`, `hzf`), cada uma com contraexemplo no ledger, mais as hipóteses-padrão importadas (`Standing`, `hV`, `hFa`, `hFa'`, `h21`) | Quase tudo. A versão com sinal finitamente suportado (`H79-P3-fin`) está DONE | Um único `sorry`: `aux_gen_ce_integrable_residual_unconfined` (`CertaintyEquivalentRule.lean:2912`). É o último caso residual da direção "não informativo ⇒ não valioso": integrabilidade de `G(x − t(x))·f(·,a')` para a regra de equivalente-certeza `t` quando a cauda superior é pesada, depois de quatro estratégias de truncamento falharem |
| **H79-R1** `GeneralSignalModel.valuable_of_informative` | Com utilidade **não separável** `H(w,a)`: informativo ⇒ valioso | 12 acrescentadas (`hband`, `hG`, `hA`, `hconc`, `hH2`, `hH1`, `hH1d`, `hsep`, `hquad`, `hquadlb`, `hreg`, `hzf`) mais 5 importadas | `aux_r1_dominates_of_routeFacts` (R1 a partir de três fatos `RouteE/F/I`) e `aux_r1_dominates_of_bounded` (payoff limitado e `A ∩ [a+ρ,∞)` compacto), ambos provados. O cone de importação **não** passa pelo `sorry` de P3/R4 | O teorema inteiro está em `sorry`. Falta o caso geral, em que os três fatos de rota não vêm de graça |
| **H79-R3-conc** `exists_dichotomousContract_of_valuable_of_riskAverse_of_concave` | Se `y` é valioso, um contrato **dicotômico** `(s(x,Y₀), s(x,Y₀ᶜ))` já domina `s(x)` | 10 acrescentadas (`hriskAverse`, `hconcave`, `hdensity`, `hsupport`, `hV`, `hFa`, `hA`, `hU`, `h21`, `hband`), mais `hcont`, do artigo | Nenhuma infraestrutura específica | O teorema inteiro está em `sorry`. Ele depende da direção de necessidade de P3 (que tem o `sorry` residual) e de uma perturbação local dicotômica **sem** `hsep`, `hquad`, `hquadlb`, `hreg`, `hzf`, `hG`, `hFa'` |
| **H79-R4-P-conc** `valuable_given_iff_informative_given_of_riskAverse` | Versão condicional de P3: o sinal `y₂` vale a pena, dado `y₁`, se e somente se é informativo dado `y₁` | 16 hipóteses no total, as mesmas de P3 na forma "dado `y₁`" | O corpo da prova está pronto | Um único `sorry`: `AdditionalSignalCertaintyEquivalent.lean:2699`, o análogo exato do residual de P3 para `Y₁ × Y₂` |

### Escolha: **H79-R1**

Os critérios foram menor árvore de dependências e menor risco técnico.

1. **Dependências isoladas.** O cone de importação de R1 (`NonseparableSignalModel` →
   `InformativeSignalDominance` → `SharingRulePerturbation` → …) não contém nenhum `sorry`. Ele
   não depende do lema residual que trava P3 e R4. R3-conc, ao contrário, depende desse residual
   **e** de mais trabalho.
2. **A lacuna já está recortada.** O regime limitado está provado, e a prova geral se reduz a
   três proposições explícitas (`auxR1RouteE/F/I`). P3 e R4 têm um `sorry` só cada, mas é o
   último caso de uma análise de casos de cerca de 3.000 linhas, e não está claro que seja
   verdadeiro sem uma hipótese extra de integrabilidade.
3. **R3-conc é o de maior risco.** O ledger traz contraexemplos que compilam em que
   "valioso via salto global de ação" não implica "valioso via contrato dicotômico". O companion
   não tem as hipóteses de regularidade local (`hsep`, `hquad`, …) que, em P3, são as que permitem
   a perturbação local. Não encontrei um contraexemplo para R3-conc, mas também não há rota de
   prova. **[hipótese]**

## Etapa 2 — Viabilidade de R1

**Enunciado.** Desde 18/12 08:54 há um **contraexemplo numérico** a `valuable_of_informative` sob as
hipóteses exatas formalizadas (nota, seção 28.6). Ele é não genérico e não está provado em Lean. Ver
"Contraexemplo numérico a R1", abaixo da tabela da etapa 3.

**A rota da referência não fecha o caso geral.** Os três fatos usados pela prova do regime
limitado **não** decorrem das hipóteses de R1:

| Fato | O que diz | Por que pode falhar | Status |
|---|---|---|---|
| `RouteF` | `∂H/∂w (w,b)` é uniformemente limitada para `w ∈ [c,m]` e `b ≥ a+ρ` | Com `A` ilimitado acima, `H(w,b) = −exp(b(1−w)) − b` é estritamente côncava em `w`, estritamente decrescente em `b` e tem `∂H/∂w(1,b) = b → ∞` | **Provado em Lean** (`H79R1RouteF.lean`, sem `sorry`) |
| `RouteE` | `b ↦ E_b[H(s(x),b)]` é semicontínua superiormente em todo `b ≠ a` perto de `a` | Com payoff ilimitado, uma massa `ε_k` que escapa para `x → ∞` quando `b → b_k` cria "buracos" (o valor em `b_k` fica abaixo do limsup). Com `ε_k ≪ k(b_k − a)²`, isso é compatível com `hquad`/`hquadlb` | esboço **[hipótese]** |
| `RouteI` | `G(x − s(x))·f(·,·,b)` é integrável para `b` perto de `a` (no caso degenerado) | Exemplo: `f(·,·,b)` contém a componente `(b − a)²·h(x)`, com `∫h = 1` e `∫x·h = ∞`, e `G(w) = w`. Então o integrando não é integrável para todo `b ≠ a`; como a integral de Bochner de uma função não integrável vale `0` no Mathlib, `hreg` continua consistente | esboço **[hipótese]** |

Nenhum desses fatos é refutação de R1, porque cada um é só uma técnica de prova. Mas o caso
geral exige argumentos novos:
- reformular `RouteF` restrita às riquezas do "conjunto bom" da perturbação;
- escolher o tamanho `t` da perturbação fora dos buracos de semicontinuidade;
- truncar o contrato na cauda superior.

## Etapa 3 — Decomposição em Lean (`HolmstromProofs/H79R1.lean`)

| Declaração | Papel | Status |
|---|---|---|
| `of_routeFacts` | R1 a partir de `RouteE/F/I` | provada, sem `sorry` (envolve a referência) |
| `of_boundedPayoff_of_routeF` | **novo**: com payoff limitado, `RouteE` e `RouteI` saem de graça e só falta `RouteF` | provada, sem `sorry` |
| `of_boundedPayoff_of_compactUpperSlices` | regime limitado da referência, rederivado | provada, sem `sorry` |
| `isCompact_inter_Ici_of_isClosed_of_bddAbove` | **novo**: `A` fechado e limitado acima ⇒ fatias superiores compactas | provada, sem `sorry` |
| `of_boundedPayoff_of_isClosed_of_bddAbove` | **proposta alternativa** (hipóteses `hX`, `hAc`, `hAb` que **não** estão no artigo) | provada, sem `sorry` |
| `gap_farActions` | payoff limitado e `¬ RouteF` | provada por casos sobre o penhasco; a dívida ficou em `gap_cliffAboveMinPay` |
| `gap_cliffAboveMinPay` | payoff limitado, `¬ RouteF` e penhasco acima de `c` | provada por casos sobre a faixa segura informativa; a dívida ficou em `gap_noSafeBand` |
| `gap_noSafeBand` | o anterior, sem faixa segura informativa | provada por casos sobre uma ação alta pouco atraente; a dívida ficou em `gap_highActionsAttractive` |
| `gap_highActionsAttractive` | o anterior, com toda ação alta ainda atraente em algum pagamento até o teto de `s` | provada por casos sobre a massa abaixo do penhasco; a dívida ficou em `gap_payTouchesCliff` |
| `gap_payTouchesCliff` | o anterior, sem `BelowCliffMass`: nos estados informativos o pagamento encosta no penhasco, ou a massa das ações altas abaixo dele some | provada por casos sobre a tentação integrada; a dívida ficou em `gap_temptationUnbounded` |
| `gap_temptationUnbounded` | o anterior, com `E_b[|∂H/∂w (s, b)|]` ilimitada nas ações altas: estados pagos logo abaixo do penhasco com massa que some, mas devagar | provada por casos sobre o cone (`ConeDirectionAvailable`, `lcz_dominates`); a dívida ficou em `gap_noConeDirection` |
| `gap_noConeDirection` | o anterior, sem cone utilizável: todo `Z` com tentação em cone limitada e `w₂ ≢ 0` fora de `Z` tem certificado de Farkas (`y` não informativo em `Zᶜ`, ou partilha de primeiro ótimo em `Zᶜ`) | provada por casos sobre o primeiro ótimo fora de `Z` (`ConeFirstBestAvailable`, `lcz_dominates_firstBest`); a dívida ficou em `gap_noConeFirstBest` |
| `gap_noConeFirstBest` | o anterior, sem primeiro ótimo fora de um `Z` utilizável | provada por casos, para qualquer sinal de `R = ∫ G(x − s) f_a`: a condição do majorante (`H_w ≥ 0` nas ações altas e `TemptationRatioMajorized`) dá contradição (`false_of_majorant_all`), assim como qualquer cobertura enumerável pelo filtro (`false_of_coneFilterCovers_all`); com `R ≠ 0` a contradição é com `no16`, com `R = 0` é com `no16` ou com `R_pos` (Borch global); sem as duas, vai para `gap_noConeCover` (nota, seções 16.11, 16.13 e 16.15) |
| `gap_noConeCover` | o anterior, **sem** a condição do majorante (falha `H_w ≥ 0` nas ações altas ou `TemptationRatioMajorized`) e `¬ ConeFilterCovers`: nenhuma sequência de conjuntos com tentação em cone limitada tem interseção nula. **Qualquer sinal de `R`**: desde 17/12 07:19 não pede mais `R ≠ 0`, e absorve o antigo `gap_coneRZero` (removido) no caso sem cobertura | provada por casos desde 17/12 23:56: um perfil de tentação estável **não gerado** fecha (`lcs_dominates_of_notSpanned`, `H79R1Stable.lean`); sem ele, vai para `gap_stableSpanned` (nota, seção 21) |
| `gap_stableSpanned` | o anterior, e **todo** perfil de tentação estável `q` (`TemptationProfileStable`: nas faixas de pagamento, `H_w(s, b)·f_b = T(b)·q + r_b` com `T(b) ≥ 0` e `∫ \|r_b\| ≤ C₀·(EU_s(a) − EU_s(b))`) tem `q/U'(s)` gerado por `f_a`, `f_a' + κ f_a` e `mrs·f_a` (`StableProfileSpanned`). Cobre a tentação errante (nenhum perfil estável) e a tentação alinhada (todos gerados; para `q = φ(x) f_a` é uma regra de Borch modificada, `lcs_spanned_payoffOnly`) | provada por casos desde 18/12 00:09: tentação limitada pela folga fecha (`lct_dominates`, `H79R1Slack.lean`); sem ela, vai para `gap_temptationOutrunsSlack` (nota, seção 22) |
| `gap_temptationOutrunsSlack` | o anterior, e a tentação **não** é limitada pela folga (`¬ TemptationSlackBounded`): em alguma faixa de pagamento, `∫ \|H_w(s, b)\|·f_b` das ações altas não é `O(EU_s(a) − EU_s(b))`. Sobram a tentação errante e a alinhada, ambas crescendo mais rápido que a folga | provada por casos desde 18/12 01:09: um perfil estável gerado que **não** é fio da navalha fecha movendo a ação (`lcm_dominates_of_notKnife`, `H79R1Move.lean`); sem ele, vai para `gap_knifeEdge` (nota, seção 24) |
| `gap_knifeEdge` | o anterior, e **todo** perfil estável é fio da navalha (`StableProfileKnife`): Borch global, ou `q/U'(s) = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` com `γ₂` entre `min(R·c, R·B)·\|γ₃\|` e `max(R·c, R·B)·\|γ₃\|` (`c, B > 0` das cotas quadráticas da escolha do agente). Sobram a tentação errante e a alinhada no fio da navalha | provada por casos desde 18/12 ~01:40: aversão ao risco ordenada com um perfil estável plano fecha (`lco_dominates_of_flat`, `H79R1Ordered.lean`); sem isso, vai para `gap_knifeEdgeCore` |
| `gap_knifeEdgeCore` | o anterior, e a aversão ao risco **não** é ordenada acima de `a` ou nenhum perfil estável é plano (`q/U'(s) = γ₁ f_a`) | provada por casos desde 18/12 05:47: distribuições distantes pouco atraentes fecham (`lcd_dominates`, `H79R1FarDist.lean`); sem isso, vai para `gap_farDistributionAttractive` |
| `gap_farDistributionAttractive` | o anterior, e as distribuições de resultado das ações distantes **continuam atraentes** sob a utilidade de qualquer ação fixa `B ≥ a`: para todo `B` e `κ > 0`, alguma ação `b ≥ B` tem `∫ H(s, B)·f_b > EU_s(a) − κ` | **`sorry` — dívida aberta**; nota, seção 26. **Numericamente falsa** desde 18/12 08:54 (nota, seção 28.6) |
| `routeE_routeI_of_pay` | **novo**: `RouteE` e `RouteI` a partir de payoff limitado **ou** de razão de verossimilhança localmente limitada | provada, sem `sorry` |
| `gap_noRouteFacts` | `RouteE` ou `RouteI` falha. Substitui, desde 17/12 07:37, a antiga folha `gap_noRouteWitness` (nenhuma testemunha), que incluía modelos em que as duas rotas valem; a testemunha `hpay` saiu de toda a cadeia `gap_farActions` … `gap_knifeEdge`, cujas dívidas ficaram mais gerais | provada por casos (nota, seção 17) |
| `gap_routeIDegenerate` | `RouteI` falha, o que força `R = 0`, utilidade esperada do principal `0` em `a` e payoff do principal não integrável em ações que acumulam em `a` (`not_routeI_iff`): caso degenerado da integral de Bochner, artefato de normalização de `G` | **`sorry` — dívida aberta**; nota, seção 17 |
| `gap_noRouteE` | `RouteI` vale e `RouteE` falha: a utilidade esperada do agente não é semicontínua superiormente em ações `b ≠ a` perto de `a`, embora seja integrável ali (`agentIntegrable_near_of_quad`); questão de regularidade (existência da melhor resposta) | **`sorry` — dívida aberta**; nota, seção 17 |
| `valuable_of_informative_of_routeFacts` | **proposta alternativa sinalizada** (17/12 07:57): as hipóteses da referência **mais** `RouteE` e `RouteI` (as duas rotas locais perto de `a`), mais fraca que `PayoffUINear a` ou qualquer testemunha de `RouteEIWitness` | provada a partir dos lemas acima, com a dívida **só** em `gap_farDistributionAttractive` (nota, seções 18, 21, 22, 24 e 26) |
| `valuable_of_informative_of_routeFacts_of_majorant` | **proposta alternativa sinalizada** (17/12 07:57): as hipóteses da referência (sem `hunique`) **mais** `RouteE`, `RouteI`, `H_w ≥ 0` nas ações altas e `TemptationRatioMajorized s a` | **provada, sem `sorry`**: refaz a análise de casos e fecha a folha com `false_of_majorant_all` (nota, seção 18). Ganho real sobre `PayoffUINear` (exemplo `esModel`), mas sob as suas hipóteses `RouteE ∧ RouteI` já dá a quarta testemunha: `RouteI ⇔ PrincipalIntegrableNear` provado, `RouteE ⇒ UtilityUpperTailUI` só no papel (nota, seção 19) |
| `valuable_of_informative_of_payoffUI` | **proposta alternativa sinalizada**: as hipóteses da referência **mais** `PayoffUINear a` (payoff uniformemente integrável perto de `a`, mais fraco que o payoff limitado) | provada como caso de `valuable_of_informative_of_routeFacts` (o payoff UI dá as duas rotas), com a dívida **só** em `gap_farDistributionAttractive` |
| `valuable_of_informative_of_payoffUI_of_majorant` | **proposta alternativa sinalizada**: as hipóteses da referência (sem `hunique`, que este ramo não usa) **mais** `PayoffUINear a`, `H_w ≥ 0` nas ações altas e `TemptationRatioMajorized s a` (até 17/12 07:19 pedia também `R ≠ 0`) | **provada, sem `sorry`**, como caso de `valuable_of_informative_of_routeFacts_of_majorant` (nota, seções 16.13, 16.15 e 18) |
| `valuable_of_informative_of_routeFacts_of_stableProfile` | **proposta alternativa sinalizada** (17/12 23:56): as hipóteses da referência (sem `hunique`) **mais** `RouteE`, `RouteI` e um perfil de tentação estável não gerado (`TemptationProfileStable s a q ∧ ¬ StableProfileSpanned s a q`) | **provada, sem `sorry`**: é `lcs_dominates_of_notSpanned`, sem nenhum caso de `gap_farActions` (nota, seção 21) |
| `valuable_of_informative_of_routeFacts_of_slack` | **proposta alternativa sinalizada** (18/12 00:09): as hipóteses da referência (sem `hunique`) **mais** `RouteE`, `RouteI` e `TemptationSlackBounded` (tentação integrada das ações altas `O(EU_s(a) − EU_s(b))` em cada faixa; implicada pela tentação integrada limitada) | **provada, sem `sorry`**: é `lct_dominates` (nota, seção 22) |
| `valuable_of_informative_of_routeFacts_of_notKnife` | **proposta alternativa sinalizada** (18/12 01:09): as hipóteses da referência (sem `hunique`) **mais** `RouteE`, `RouteI` e um perfil estável que não é fio da navalha (`TemptationProfileStable s a q ∧ ¬ StableProfileKnife s a q`). Contém `…_of_stableProfile` | **provada, sem `sorry`**: `lcs_dominates_of_notSpanned` ou `lcm_dominates_of_notKnife` (nota, seção 24) |
| `valuable_of_informative_candidate` | **mesmas hipóteses e conclusão** do `valuable_of_informative` da referência; prova por casos | provada a partir dos lemas acima, com a dívida só em `gap_farDistributionAttractive`, `gap_routeIDegenerate` e `gap_noRouteE` |
| `valuable_of_informative_corrected` | **R1 corrigido, versão oficial** (18/12; proposta alternativa sinalizada): as hipóteses da referência (sem `hunique`) **mais** `RouteEIWitness s a` e `FarDistributionUnattractive s a` | **provada, sem `sorry`**: as rotas saem de `routeE_routeI_of_pay`, e o resto é `…_of_farDist`. Não depende de nenhuma folha aberta (checado em `Checks.lean`) |
| `valuable_of_informative_corrected_of_boundedPayoff` | o anterior com payoff limitado (`\|x\| ≤ X` q.c., o regime da referência): a única hipótese extra é `FarDistributionUnattractive s a` | **provada, sem `sorry`** |

Desde a seção 14 da nota, os lemas `gap_farActions` … `gap_payTouchesCliff` recebem `RouteE` e
`RouteI` em vez do payoff limitado. Assim a mesma árvore de casos cobre também os regimes de
payoff ilimitado. Até 17/12 07:37 eles recebiam também a testemunha `hpay : RouteEIWitness`; como
nenhum lema provado a usava, ela saiu (nota, seção 17).

Resultado: o `sorry` monolítico da referência vira duas lacunas nomeadas e bem delimitadas
("ações distantes com pagamento encostando no penhasco" e "nenhuma testemunha de `RouteE` e
`RouteI`"). Tudo o que está fora delas está provado. (Estado em 18/12 05:47: as folhas abertas são
`gap_farDistributionAttractive`, `gap_routeIDegenerate` e `gap_noRouteE`; ver a tabela acima.) Nenhuma
definição da referência foi alterada e nenhuma hipótese foi removida. As versões com
hipóteses extras estão marcadas como **proposta alternativa**.

**Suspeita sobre R1 (18/12 07:28; nota, seção 27; numérico, não formalizado).** A folha
`gap_farDistributionAttractive` é, no papel, o caso de Chaigneau, Edmans e Gottlieb (*Games and
Economic Behavior*, 2019): um sinal informativo sem valor porque dois ICs ativos têm o mesmo
preço-sombra. Aqui o segundo IC está "no infinito", porque a folga `δ₀` da referência deixa
folgadas as ações distantes atingidas. Um fio da navalha local existe numericamente
(`notas/h79r1_knife_local.py`). Se o modelo completo fechar, R1 como está formalizado é falso, mas
só de forma não genérica. Os corolários sem `sorry` acima são as versões corretas.

**Contraexemplo numérico a R1 (18/12 08:54; nota, seções 28.5 e 28.6; numérico, não formalizado).**
O modelo completo fechou:

- dois resultados, `x ∈ {0, X}`, e `y` divide só `x = 0`, na célula `(0,0)` (rara, `r₀ = 0,05`) e na
  célula `(0,1)`;
- `H(w, b) = −e^{−w} − V(b) − Φ(w, b)`, com um penhasco `Φ` que pune salários abaixo de `w₀` nas
  ações altas;
- piso salarial `c = w₀ − 0,01`, que vale também para o contrato que domina (`InClass`).

No fio da navalha (`β = 0,0151`), o contrato só-x é ótimo também com `y`:

- força bruta (até 201 salários) e programas convexos por ação;
- 300 reinícios de Nelder–Mead;
- robusto em `r₀ ∈ [0,02; 0,2]` e `cf ∈ [0,01; 0,3]`.

As hipóteses de `valuable_of_informative` foram conferidas no papel. No papel, o modelo cai em
`gap_farDistributionAttractive`, como esperado. Sem piso, o fio força `X > s_X − w₀`, e uma fuga
para ações distantes sempre vence (seção 28.5). Conclusão: **R1, como está formalizado, é falso de forma
não genérica**, e `gap_farDistributionAttractive` não pode ser provado sem hipótese extra. As
versões com hipótese extra já provadas sem `sorry` (por exemplo, `…_of_farDist`) continuam valendo.

### O caso `gap_farActions` (`HolmstromProofs/H79R1FarActions.lean`)

| Declaração | Papel | Status |
|---|---|---|
| `tangent_le`, `deriv_bounds` | função com `φ'' < 0` fica abaixo da tangente; a derivada fica entre diferenças unitárias | provadas, sem `sorry` |
| `H_shift_le` | **lema do envelope**: `H(w+τ, b) ≤ H(w, b') + ε·\|∂H/∂w (w, b')\|` para `b' ≤ b`, `\|τ\| ≤ ε` | provada, sem `sorry` |
| `routeF_of_farUtilityBoundedBelow` | **caracterização**: `H` limitada inferiormente nas ações distantes ⇒ `RouteF` | provada, sem `sorry` |
| `not_farUtilityBoundedBelow_of_not_routeF` | no caso aberto, a utilidade vai a `−∞` nas ações distantes | provada, sem `sorry` |
| `of_boundedPayoff_of_farUtilityBoundedBelow` | **proposta alternativa** (hipóteses `hX`, `hlb` que **não** estão no artigo); cobre, por exemplo, `A` ilimitado com `H = U(w) − V(b)` e `V` limitado | provada, sem `sorry` |

Com isso, `gap_farActions` fica reduzido ao caso em que a utilidade do agente vai a `−∞` nas
ações altas. Na [nota](notas/H79R1-gap-farActions.md) há um esboço **[hipótese]** que exclui as
ações distantes sem `RouteF`. Ele vale quando a perturbação só aumenta o pagamento em estados de
pagamento alto e as ações distantes mantêm probabilidade positiva nos estados de pagamento
baixo. O caso em que essa probabilidade vai a zero é onde procurar um contraexemplo.

### O caso "penhasco em `c` ou abaixo" (`HolmstromProofs/H79R1Cliff.lean`)

Na prova da referência, `RouteF` só serve para limitar `∂H/∂w` nas ações distantes. Só
importam as riquezas que o contrato perturbado de fato paga, e elas ficam em
`[c + 1/(2K), d + K + 1]`, nunca em `c` exatamente.

| Declaração | Papel | Status |
|---|---|---|
| `lcRouteFAbove` | `RouteF` restrita às riquezas `w ≥ c + γ`, para todo `γ > 0` | definição |
| `lc_pert_diff_bound`, `lc_delta_abs_le`, `lc_far_excluded` | versões dos lemas da referência que só pedem `lcRouteFAbove` | provadas, sem `sorry` |
| `lc_best_response`, `lc_dominates_caseA`, `lc_dominates_caseC` | **cópias literais** da referência, com `hRF` trocado pela conclusão de `far_excluded` (**duplicação sinalizada**: os lemas originais pedem `hRF` explicitamente) | provadas, sem `sorry` |
| `lc_dominates_of_routeFAbove` | R1 a partir de `RouteE`, `lcRouteFAbove` e `RouteI` | provada, sem `sorry` |
| `CliffAtOrBelowMinPay`, `routeFAbove_of_cliff` | em toda riqueza `w > c`, a utilidade fica limitada inferiormente nas ações `b ≥ a` ⇒ `lcRouteFAbove` | provada, sem `sorry` |
| `of_boundedPayoff_of_cliff` | **proposta alternativa** (hipóteses `hX`, `hcl`, que não estão no artigo): R1 com payoff limitado e penhasco em `c` ou abaixo | provada, sem `sorry` |

As declarações `lc_*` ficam no namespace da referência
(`Papers.Holmstrom1979.GeneralSignalModel`) para que as provas copiadas mantenham a notação de
ponto. Nenhum arquivo da referência foi editado.

### Penhasco acima de `c` (`HolmstromProofs/H79R1Band.lean`)

O que importa é onde `∂H/∂w` explode, não onde a utilidade explode. No exemplo
`−exp(b(1−w)) − b`, a utilidade vai a `−∞` em toda riqueza, mas a derivada é limitada por 2 em
toda faixa `w ≥ 3/2` (`exModel_routeFOn`).

| Declaração | Papel | Status |
|---|---|---|
| `lcRouteFOn` | `RouteF` numa faixa de riqueza `[lo, hi]` | definição |
| `lcb_pert_diff_bound`, `lcb_delta_abs_le`, `lcb_far_excluded` | ações distantes excluídas para toda perturbação suportada em estados com pagamento numa faixa onde vale `lcRouteFOn` | provadas, sem `sorry` |
| `lcb_trichotomy` | a tricotomia da referência aplicada a `ν` restrita a um conjunto `S` onde (16) falha; a direção de melhora se anula fora de `S` | provada, sem `sorry` |
| `SafeInformativeBand`, `lc_dominates_of_safeBand` | R1 a partir de `RouteE`, `RouteI` e uma faixa segura informativa | provada, sem `sorry` |
| `of_boundedPayoff_of_safeBand` | **proposta alternativa** (hipóteses `hX`, `hSB`, que não estão no artigo) | provada, sem `sorry` |
| `exModel_routeFOn` | no exemplo, `RouteF` vale em `[3/2, hi]` | provada, sem `sorry` |

### Sem faixa segura: ação alta pouco atraente (`HolmstromProofs/H79R1HighAction.lean`)

Com payoff limitado, todo contrato paga em `[c, d + X]`. Se alguma ação `B ≥ a` dá ao agente menos
que `EU_s(a)` em todos esses pagamentos, as ações acima de `B` ficam excluídas para qualquer
contrato. Entre `a` e `B`, `H` fica presa entre `H(·, B)` e `H(·, a)`, o que limita a derivada.

| Declaração | Papel | Status |
|---|---|---|
| `HighActionUnattractive` | existe `B ≥ a` com `H(w, B) < EU_s(a)` para todo `w ∈ [c, d + X]` | definição |
| `lch_far_excluded`, `lch_dominates` | exclusão das ações distantes e R1, sem `RouteF` e com a tricotomia original | provadas, sem `sorry` |
| `PayCeilingUnattractive`, `payCeiling_of_highAction` | versão mais fraca: só os pagamentos até o teto `S` de `s` importam | definição e lema provado |
| `lch_far_excluded'` | exclusão das ações distantes só com o teto (sem payoff limitado) | provada, sem `sorry` |
| `of_boundedPayoff_of_payCeiling`, `of_boundedPayoff_of_highActionUnattractive` | **propostas alternativas** (hipótese `hHU`, que não está no artigo) | provadas, sem `sorry` |
| `exH_highActionUnattractive` | o exemplo `−exp(b(1−w)) − b` satisfaz a condição (`H(w, B) ≤ −B`) | provada, sem `sorry` |

### Modelo do penhasco (`HolmstromProofs/H79R1CliffModel.lean`)

`H(w, b) = −exp(−w) − (exp(b(1−w)) − 2)/b`, `A = (1, ∞)`, `c = 0`: penhasco em `w = 1 > c` e
limite finito acima dele. Os lemas valem para todo modelo com esse `A`, `H` e `c`.

| Declaração | Papel | Status |
|---|---|---|
| `clModel_agentRiskAverse`, `clModel_marginalDisutilityPos`, `clModel_isPreconnected` | hipóteses de R1 que só envolvem `H` | provadas, sem `sorry` |
| `clModel_not_routeF`, `clModel_not_cliffAtOrBelowMinPay` | `RouteF` falha e o penhasco fica acima de `c` | provadas, sem `sorry` |
| `clModel_routeFOn` | derivada limitada acima do penhasco | provada, sem `sorry` |
| `clModel_H_gt`, `clModel_not_payCeiling` | toda ação alta continua atraente em pagamentos `≥ 1` | provadas, sem `sorry` |
| `clModel_belowCliffMass` | estados pagos `≤ w₀ < 1` com massa limitada por baixo dão `BelowCliffMass` | provada, sem `sorry` |

Instância numérica: `notas/h79r1_cliff_numeric.py` (nota, seção 12).

### Massa abaixo do penhasco (`HolmstromProofs/H79R1BelowCliff.lean`)

Uma ação alta pode ser muito atraente em pagamentos altos, desde que seja punida o bastante nos
estados pagos perto ou abaixo do penhasco. Se uma ação `b ≥ B` põe massa `≥ P` num conjunto
`Z` onde `s ≤ w₀`, e `H(·, b) ≤ m` nos pagamentos de `Z` e `≤ T` em todos, então
`EU_σ(b) ≤ T + (m − T)·P` para todo contrato perto de `s`.

| Declaração | Papel | Status |
|---|---|---|
| `BelowCliffMass` | a cota acima fica `κ` abaixo de `EU_s(a)` para toda `b ≥ B` | definição |
| `belowCliffMass_of_payCeiling` | o teto pouco atraente é o caso `Z = ∅` | provada, sem `sorry` |
| `lcm_far_excluded`, `lcm_dominates` | exclusão das ações distantes e R1, sem payoff limitado e sem `RouteF` | provadas, sem `sorry` |
| `of_boundedPayoff_of_belowCliffMass` | **proposta alternativa** (hipótese `hBC`, que não está no artigo) | provada, sem `sorry` |

### Payoff ilimitado: testemunhas de `RouteE` e `RouteI` (`HolmstromProofs/H79R1Unbounded.lean`)

O payoff limitado só servia para obter `RouteE` e `RouteI`; os lemas de ações distantes nunca o
usam de outro modo. Uma razão de verossimilhança localmente limitada também dá as duas rotas.

| Declaração | Papel | Status |
|---|---|---|
| `LocalLikelihoodRatioBound` | para `b, b'` perto de `a`, `f(·, b') ≤ K·f(·, b)` q.c. | definição |
| `lcu_routeI` | `RouteI`: `|G(x − s)·f(·, b)| ≤ K·|G(x − s)·f(·, a)|`, integrável pela viabilidade de `(s, a)` | provada, sem `sorry` |
| `lcu_routeE` | `RouteE` por convergência dominada: `H(s, ·)` fica entre os extremos da janela e a razão limita a densidade | provada, sem `sorry` |
| `UtilityBoundedNear`, `PrincipalIntegrableNear` | `|H(s, b)| ≤ C` q.c. para `b` perto de `a`; `G(x − s)·f(·, b)` integrável perto de `a` | definições |
| `lcu_routeE_of_utility` | `RouteE` com utilidade limitada perto de `a` (a prova da referência, por Scheffé, só usa a cota de `H(s, ·)`) | provada, sem `sorry` |
| `lcu_routeE_of_tail` | `RouteE` com utilidade limitada inferiormente e cauda superior uniformemente integrável perto de `a` (nota, seção 14.2) | provada, sem `sorry` |
| `routeEIWitness_of_payoffUI` | payoff uniformemente integrável perto de `a` (por exemplo, segundo momento limitado) implica `RouteEIWitness`; via `principalIntegrableNear_of_moment`, `upperTailUI_of_payoffUI` e `aux_H_antitoneOn` (nota, seção 14.3) | provada, sem `sorry` |
| `lcu_routeE_of_upperTail` | `RouteE` só com a cauda superior uniformemente integrável, sem cota inferior (truncagem dupla; a cauda inferior em `b₀` sai por convergência dominada); quarta testemunha de `RouteEIWitness` | provada, sem `sorry` |
| `RouteEIWitness`, `lcu_routeE_routeI` | as três testemunhas (payoff limitado, razão limitada, utilidade limitada + principal integrável) dão as duas rotas | provada, sem `sorry` |
| `clModel_utilityBoundedNear` | o modelo do penhasco tem utilidade limitada perto de `a > 1` para todo contrato com `s ≥ 0`, **qualquer que seja o payoff** | provada, sem `sorry` |

### Tentação integrada (`HolmstromProofs/H79R1Temptation.lean`)

Pela concavidade de `H(·, b)`, a perturbação muda a utilidade esperada da ação alta `b` em no
máximo `K|t|C·E_b[|∂H/∂w (s, b)|]`. Basta limitar essa média, e não a derivada ponto a ponto.

| Declaração | Papel | Status |
|---|---|---|
| `IntegratedTemptationBounded` | `E_b[1{s ∈ [c + γ, m]}·|∂H/∂w (s, b)|]` integrável e limitada nas ações `b ≥ a + ρ` | definição |
| `lci_delta_le` | `EU_σ(b) − EU_s(b) ≤ K|t|C·E_b[...]` (tangente de uma função côncava) | provada, sem `sorry` |
| `lci_far_excluded`, `lci_dominates` | exclusão das ações distantes e R1, sem payoff limitado e sem `RouteF` | provadas, sem `sorry` |

No modelo do penhasco a condição só falha por estados pagos estritamente abaixo do penhasco
cuja massa some mais devagar que `exp(−b(1 − s))`. A nota (seção 15) mostra um exemplo em que a
perturbação que **sobe** esse pagamento torna as ações muito altas lucrativas para todo `t`.
É o primeiro mecanismo concreto em que a abordagem local quebra, mas ainda não é contraexemplo
a R1.

### Tricotomia em cone (`HolmstromProofs/H79R1Cone.lean`, em andamento)

Para não tentar as ações altas, a perturbação só deve **baixar** o pagamento nos estados logo
abaixo do penhasco (`η ≤ 0` num conjunto `Z`). Essas direções formam um cone, não um subespaço.
A imagem do cone pelos três funcionais da tricotomia é um cone de `ℝ³`, e por isso basta
Hahn–Banach em dimensão finita.

| Declaração | Papel | Status |
|---|---|---|
| `cone_alternative` | ou existe direção do cone com `ℓ₁ > 0`, `ℓ₂ = 0`, `ℓ₃ < 0`, ou existe certificado de Farkas `ψ₁ ≤ 0 ≤ ψ₃` com `ψ₁ℓ₁ + ψ₂ℓ₂ + ψ₃ℓ₃ ≥ 0` no cone | provada, sem `sorry` (abstrata) |
| `aux_cone_trichotomy` | a mesma alternativa com as funções-teste da referência e `η ≤ 0` q.c. em `Z`; o certificado vira `g = 0` q.c. fora de `Z` e `g ≤ 0` q.c. em `Z` | provada, sem `sorry` |

| `lcFarExclPos`, `lc_dominates_caseA'`, `lc_dominates_caseC'` | exclusão unilateral (`0 ≤ t ≤ t₁`), suficiente para a dominação | provadas, sem `sorry` |
| `lcz_sigma_le`, `lcz_delta_le` | com `t ≥ 0` e `η ≤ 0` em `Z`, `σ ≤ s` em `Z`, e só a parte negativa de `∂H/∂w` tenta ali | provadas, sem `sorry` |
| `ConeTemptationBounded`, `lcz_far_excluded`, `lcz_dominates_caseA` | ações distantes excluídas e R1 para uma direção do cone | provadas, sem `sorry` |

No modelo do penhasco, `∂H/∂w > 0`, e a condição só olha os estados fora de `Z`. O exemplo da
seção 15 da nota deixa de ser obstáculo para direções do cone. A direção `η₀` vem do lema da
referência (`lcz_coneDirection`), e `lcz_dominates` dá R1 quando existe um cone utilizável
(`ConeDirectionAvailable`). O resíduo é `gap_noConeDirection` (nota, seção 16.3).

`coneCertificate_cases`, `noConeDirection_cases` e `lcz_mrs_pos` (provadas, sem `sorry`) dizem o
que o certificado de Farkas em `Z` significa: o escore em `a` é função só de `x` em `Zᶜ`, ou a
partilha é de primeiro ótimo em `Zᶜ` (`mrs ≡ α`, e `mrs ≤ α` em `Z`). O caso do escore é local
(só a ação `a`), mas a referência já faz a ponte para a informatividade global:
`AuxR1Setup.no16 : ¬ Eq16At a` vem de `hinf` e da classe da nota de rodapé 21. Uma versão
anterior deste README dizia o contrário; ver a nota, seção 16.4, ressalva corrigida.

O caso de primeiro ótimo é fechado em `HolmstromProofs/H79R1ConeC.lean` (sem `sorry`):
`aux_cone_offZ_direction` constrói uma direção nula em `Z` com `ℓ₁ = 0` e `ℓ₂ = 1`, e
`lcz_dominates_caseC` é o caso C da referência com `mrs ≡ α` só no suporte da direção, e com
`α > 0` e `R > 0` como hipóteses. `lcz_dominates_caseC_neg` é a versão espelhada para `R < 0`
(o agente desce). Juntos dão `lcz_dominates_firstBest` sob `R ≠ 0`. O resíduo é
`gap_noConeFirstBest` (nota, seção 16.5).

Em `HolmstromProofs/H79R1ConeFilter.lean` (sem `sorry`): os `Z` com tentação em cone limitada
são fechados para cima e para interseções finitas (`coneTemptationBounded_mono`,
`coneTemptationBounded_inter`), e `Z = ∅` equivale à tentação integrada limitada
(`coneTemptationBounded_empty_iff`). No resíduo eles formam um filtro próprio, e o escore em `a`
só pode depender de `y` no núcleo desse filtro (`noCone_score_inter`; nota, seção 16.7).

### O caso do perfil de tentação estável (`HolmstromProofs/H79R1Stable.lean`, 17/12 23:56)

Corta `gap_noConeCover` (nota, seção 21). A cota tangente de `lcz_delta_le` majora `|σ − s|` e
perde o cancelamento entre estados em que o pagamento sobe e estados em que ele desce; aqui o sinal
é mantido.

| Declaração | Papel | Status |
|---|---|---|
| `four_alternative`, `aux_four_alternative` | alternativa de Gordan com quatro funcionais: ou há `η` com `ℓ₁ > 0`, `ℓ₂ = 0`, `ℓ₃ < 0`, `ℓ₄ < 0`, ou `ψ₁ℓ₁ + ψ₂ℓ₂ + ψ₃ℓ₃ + ψ₄ℓ₄ = 0` com `ψ₁ ≤ 0 ≤ ψ₃, ψ₄` não todos nulos (abstrata e com as funções-teste da referência) | provadas, sem `sorry` |
| `lcs_expand` | expansão com sinal: `0 ≤ (σ_t − s)·U'(s) − tη ≤ ε·\|t\|·\|η\|` no conjunto bom (concavidade e continuidade uniforme de `U'`) | provada, sem `sorry` |
| `TemptationProfileStable`, `stableWeight` | **hipótese de caso nova, sinalizada**: nas faixas de pagamento, `H_w(s, b)·f_b = T(b)·q + r_b` com `T(b) ≥ 0` e `∫ \|r_b\| ≤ C₀·(EU_s(a) − EU_s(b))` nas ações altas (desde 18/12 00:22; antes, `∫ \|r_b\|` limitado); peso `q/U'(s)` | definições |
| `TemptationProfileStableBounded`, `temptationProfileStable_of_bounded` | a primeira versão (resto limitado) implica a atual, porque a folga é pelo menos `δ(ρ)` | provada, sem `sorry` |
| `lcs_delta_le`, `lcs_far_excluded`, `lcs_dominates_caseA` | cota com sinal da utilidade das ações altas; ações distantes excluídas e R1 para uma direção com `∫ η q/U'(s) < 0` | provadas, sem `sorry` |
| `StableCertificate`, `lcs_direction_or_certificate`, `lcs_certificate_cases` | ou há direção do caso A com `∫ η q/U'(s) < 0`, ou o certificado de quatro termos, que dá Borch global (`ψ₄ = 0`) ou `q/U'(s)` gerado por `f_a`, `f_a' + κ f_a`, `mrs·f_a` (`ψ₄ > 0`) | provadas, sem `sorry` |
| `lcs_borch_dominates_or_spanned` | com Borch global (`R > 0` por `R_pos`): direção do caso C com `∫ η q/U'(s) < 0` domina (`lcz_dominates_caseC`), ou `q/U'(s)` é gerado por `f_a` e `f_a' + κ f_a` | provada, sem `sorry` |
| `StableProfileSpanned`, `lcs_dominates_or_spanned`, `lcs_dominates_of_notSpanned` | um perfil estável **não gerado** dá R1 (com `RouteE` e `RouteI`). Desde 18/12 01:09 `StableProfileSpanned` guarda os sinais do certificado: `γ₁ ≥ 0` e `γ₃ ≤ 0` (ramo sem Borch), ou `γ₂ ≥ 0` e `γ₃ = 0` (ramo de Borch) | provadas, sem `sorry` |
| `lcs_spanned_payoffOnly` | se `q = φ(x)·f_a` é gerado, sobra a regra de Borch modificada `φ(x)/U'(s) = γ₁ + γ₃·mrs(x)`, com `γ₁ ≥ 0 ≥ γ₃` ou `γ₃ = 0` | provada, sem `sorry` |
| `lcs_temptationSlackBounded_of_zero`, `lcs_profile_nonzero` | perfil estável nulo dá `TemptationSlackBounded`; no resíduo nenhum perfil estável é nulo | provadas, sem `sorry` |

O resíduo era `gap_stableSpanned`: tentação errante (nenhum perfil estável) ou tentação alinhada
(todo perfil estável gerado). Nos dois casos o método local não fecha (nota, seções 20.5 e 21.5).
Desde 18/12 00:09 ele é cortado pela folga (próxima seção).

### Tentação limitada pela folga (`HolmstromProofs/H79R1Slack.lean`, 18/12 00:09)

Corta `gap_stableSpanned` (nota, seção 22). A seção 15 comparava o ganho de uma ação alta com a
folga uniforme `δ(ρ)`; aqui ele é comparado com a folga da própria ação, `EU_s(a) − EU_s(b)`.

| Declaração | Papel | Status |
|---|---|---|
| `TemptationSlackBounded` | **hipótese de caso nova, sinalizada**: em cada faixa de pagamento, `∫ \|H_w(s, b)\|·f_b ≤ L·(EU_s(a) − EU_s(b))` nas ações `b ≥ a + ρ` | definição |
| `temptationSlackBounded_of_integrated` | a tentação integrada limitada implica a condição (a folga é pelo menos `δ(ρ)`) | provada, sem `sorry` |
| `lct_far_excluded` | com a condição, toda direção limitada num conjunto bom exclui as ações distantes | provada, sem `sorry` |
| `lct_dominates` | R1 com `RouteE`, `RouteI` e a condição, pela tricotomia da referência | provada, sem `sorry` |

O resíduo era `gap_temptationOutrunsSlack`: tentação errante ou alinhada, crescendo mais rápido que
a folga em alguma faixa (nota, seção 22.5). Desde 18/12 01:09 ele é cortado movendo a ação
(próxima seção).

### Mover a ação sem Borch (`HolmstromProofs/H79R1Move.lean`, 18/12 01:09)

Corta `gap_temptationOutrunsSlack` (nota, seção 24). O caso C da referência move a ação do agente,
mas só com Borch global (`mrs ≡ α`). Aqui a direção tem `∫ η f_a = 0` e `∫ η (f_a' + κ f_a) = θ`
(`θ = ±1`), sem Borch: a ação sobe (`θ = 1`) ou desce (`θ = −1`) de `θ·e`, com
`e ∈ [t·c, t·B]`, `c = 1/(16 K_q)` e `B = 1 + 3/k` (cotas quadráticas da escolha do agente). O
principal ganha `R·θ·e − t·∫ mrs·η·f_a + o(t)`, com `R = ∫ G(x − s) f_a'`.

| Declaração | Papel | Status |
|---|---|---|
| `lcm_dominates_move` | existem `c, B > 0` tais que toda direção limitada num conjunto bom, que exclui as ações distantes, com `∫ η f_a = 0`, `∫ η (f_a' + κ f_a) = θ` e `∫ mrs·η·f_a < θ·R·c` e `< θ·R·B`, dá R1 | provada, sem `sorry` |
| `lcm_direction_or_certificate` | para `θ = ±1` e um nível `λ`: ou há direção com `∫ mrs·η·f_a < λ` e `∫ η q/U'(s) < 0`, ou Borch global, ou `q/U'(s) = γ₁ f_a + γ₂ (f_a' + κ f_a) + γ₃ mrs·f_a` com `γ₃ ≤ 0` e `θ·γ₂ ≥ λ·\|γ₃\|` (alternativa de quatro funcionais com o peso `mrs·f_a − λθ (f_a' + κ f_a)`) | provada, sem `sorry` |
| `lcm_rep_unique` | sem Borch, os coeficientes `γ₂`, `γ₃` da representação são únicos (`no16` e o suporte de `f_a`) | provada, sem `sorry` |
| `StableProfileKnife` | **definição de caso nova, sinalizada**: Borch global, ou representação com os sinais de `StableProfileSpanned` e `γ₂` entre `min(R·c, R·B)·\|γ₃\|` e `max(R·c, R·B)·\|γ₃\|` | definição |
| `lcm_dominates_or_knife`, `lcm_dominates_of_notKnife` | um perfil estável gerado domina movendo a ação para cima ou para baixo, ou é fio da navalha | provadas, sem `sorry` |

Com a curvatura exata `2k` da utilidade do agente em `a`, a faixa vira o valor único
`γ₂ = R·|γ₃|/(2k)`. Consequências: se `γ₃ = 0` (ramo de Borch ou perfil `q/U'(s) = γ₁ f_a`), a faixa
força `γ₂ = 0`; se `R = 0`, também. O resíduo é `gap_knifeEdge`: tentação errante, ou todo perfil
estável no fio da navalha (nota, seção 24.6).

### Aversão ao risco ordenada (`HolmstromProofs/H79R1Ordered.lean`, 18/12 ~01:40)

Corta `gap_knifeEdge` (nota, seção 24.7). A hipótese nova, **sinalizada**, `RiskAversionOrderedAbove a`
diz que o agente é pelo menos tão avesso ao risco nas ações `b > a` quanto em `a` (Arrow–Pratt:
`H(·, b) = φ_b ∘ H(·, a)` com `φ_b` côncava). Com ela, o ganho de uma ação alta sob a perturbação
sai sem erro de expansão, e `∫ η·q/U'(s) ≤ 0` (não estrito) já exclui as ações distantes.

| Declaração | Papel | Status |
|---|---|---|
| `RiskAversionOrderedAbove`, `StableProfileFlat` | **definições de caso novas, sinalizadas** | definições |
| `riskAversionOrderedAbove_of_separable` | `H(w, b) = g(b)·U(w) − V(b)` com `g(a) > 0` é ordenada (com igualdade) | provada, sem `sorry` |
| `lco_real_bound`, `lco_delta_le`, `lco_far_excluded` | cota exata do ganho das ações altas e exclusão das distantes com `∫ η q/U'(s) ≤ 0` | provadas, sem `sorry` |
| `lco_move_direction`, `lco_dominates_flat`, `lco_dominates_of_flat` | um perfil estável plano (`q/U'(s) = γ₁ f_a`) fecha R1 movendo a ação (sem Borch, ou com Borch, que dá `R > 0`) | provadas, sem `sorry` |
| `valuable_of_informative_of_routeFacts_of_orderedFlat` | corolário: rotas + ordem + perfil plano dão R1 | provada, sem `sorry` |

### Distribuições distantes pouco atraentes (`HolmstromProofs/H79R1FarDist.lean`, 18/12 05:47)

Corta `gap_knifeEdgeCore` (nota, seção 26). As cotas anteriores controlavam o ganho de uma ação
distante `b` em primeira ordem, por `∂H/∂w (s, b)`, que pode explodir. Aqui o argumento é global:
com `MarginalDisutilityPos`, `H(w, b) ≤ H(w, B)` para todo salário e todo `b ≥ B`. Então a utilidade
do agente em `b`, sob qualquer contrato, é no máximo a da distribuição `f_b` avaliada com a
utilidade fixa `H(·, B)`. Um único Lipschitz de `H(·, B)` controla a perturbação de forma uniforme em
`b`. As ações entre `a + ρ` e `B` formam um compacto, onde `∂H/∂w` é limitada.

| Declaração | Papel | Status |
|---|---|---|
| `FarDistributionUnattractive` | **definição de caso nova, sinalizada**: há `B ≥ a` e `κ > 0` com `∫ H(s, B)·f_b ≤ EU_s(a) − κ` em toda ação `b ≥ B`. Versão integrada de `PayCeilingUnattractive`, sem exigir `s` limitado | definição |
| `lcd_pointwise_le`, `lcd_far_excluded` | exclusão das ações distantes em **toda** direção limitada num conjunto bom | provadas, sem `sorry` |
| `lcd_dominates`, `valuable_of_informative_of_routeFacts_of_farDist` | rotas + distribuições distantes pouco atraentes dão R1 pela tricotomia da referência (sem cota no payoff, em `s` ou na tentação) | provadas, sem `sorry` |

### Verificação

`lake build` passa (8606 jobs; `Concave.lean` importa o Mathlib inteiro, cujos `.olean` vêm do
cache). `lake env lean HolmstromProofs/Checks.lean` mostra que só
`valuable_of_informative_candidate`, `valuable_of_informative_of_routeFacts`,
`valuable_of_informative_of_payoffUI` e os `gap_*` provados
por casos dependem de `sorryAx`, e isso vem apenas das três folhas `gap_farDistributionAttractive`,
`gap_routeIDegenerate` e `gap_noRouteE` (os dois corolários com as rotas, só de
`gap_farDistributionAttractive`). Todas as outras declarações usam apenas `propext`,
`Classical.choice` e `Quot.sound`; entre elas os corolários sem `sorry`
`valuable_of_informative_of_routeFacts_of_majorant`,
`valuable_of_informative_of_payoffUI_of_majorant`,
`valuable_of_informative_of_routeFacts_of_stableProfile`,
`valuable_of_informative_of_routeFacts_of_slack`,
`valuable_of_informative_of_routeFacts_of_notKnife`,
`valuable_of_informative_of_routeFacts_of_orderedFlat` e
`valuable_of_informative_of_routeFacts_of_farDist`, os 20 lemas de `H79R1Stable.lean`, os 3 de
`H79R1Slack.lean`, os 5 de `H79R1Move.lean`, os 7 de `H79R1Ordered.lean` e os 3 de
`H79R1FarDist.lean`. `gap_routeIDegenerate` e `gap_noRouteE` estão
**congeladas** desde 17/12 07:57 (nota, seções 17 e 18). A folha congelada `gap_noConeCover` foi
substituída por `gap_stableSpanned` às 23:56 de 17/12, esta por `gap_temptationOutrunsSlack` às
00:09 de 18/12, esta por `gap_knifeEdge` às 01:09 de 18/12, esta por `gap_knifeEdgeCore` por volta
de 01:40 e esta por `gap_farDistributionAttractive` às 05:47 de 18/12.

`Checks.lean` também checa as dependências com os comandos `#assert_depends` e
`#assert_not_depends`, que percorrem transitivamente as constantes usadas nos tipos e nos valores
e dão erro se a expectativa falhar. Verificado: `valuable_of_informative_of_routeFacts` e
`valuable_of_informative_of_payoffUI` **não** dependem de `gap_noRouteFacts`,
`gap_routeIDegenerate` nem `gap_noRouteE`, e dependem de `gap_farDistributionAttractive`. Controle
positivo: `valuable_of_informative_candidate` depende das quatro (nota, seção 19.4). Também:
`gap_noConeCover` usa `lcs_dominates_of_notSpanned` e `gap_stableSpanned`; `gap_stableSpanned`
usa `lct_dominates` e `gap_temptationOutrunsSlack`; `gap_temptationOutrunsSlack` usa
`lcm_dominates_of_notKnife` e `gap_knifeEdge`; e os corolários `…_of_stableProfile`,
`…_of_slack` e `…_of_notKnife` não dependem de `gap_knifeEdge` (nota, seções 21.4, 22.4 e 24.5);
`gap_knifeEdge` usa `lco_dominates_of_flat` e `gap_knifeEdgeCore`; `gap_knifeEdgeCore` usa
`lcd_dominates` e `gap_farDistributionAttractive`; e os corolários `…_of_orderedFlat` e
`…_of_farDist` não dependem de `gap_farDistributionAttractive` (nota, seção 26).

### Histórico: riscos previstos antes da primeira compilação

O código foi escrito sem compilador. No primeiro `lake build`, o único ajuste necessário foi
trocar `le_or_lt` (que não existe nesta versão do Mathlib) por `le_or_gt`. A lista abaixo fica
como registro do que se previa:

1. **`HasDerivAt.congr_deriv … (by ring)`** em `H79R1RouteF.lean`. Se os termos de derivada
   vierem com lambdas sem β-redução, o `ring` pode falhar. Alternativa: `convert h using 1; ring`,
   ou `simp only []` antes do `ring`.
2. **`nlinarith`** em `exH_deriv_b_neg`. Se não achar a combinação, troque pelos produtos
   explícitos (`mul_lt_mul_of_pos_left`, `hprod`) e `linarith`.
3. **Formas de `hasDerivAt_id'`, `HasDerivAt.const_sub`, `.const_mul`, `.mul_const`, `.exp`,
   `.neg`, `.sub_const`, `.sub`**: as assinaturas são estáveis no Mathlib, mas a ordem dos
   argumentos de `const_sub` mudou em versões antigas.
4. **`TopologicalSpace.IsSeparable.of_separableSpace … |>.exists_countable_dense_subset`** e a
   ordem do construtor anônimo de `AuxR1Setup`. Ambas foram copiadas da referência
   (`NonseparableBoundedRegime.lean`), então o risco é baixo.
5. **`isCompact_Icc (a := t) (b := B)`** com `IsCompact.of_isClosed_subset`. Se os argumentos
   nomeados não baterem, use `isCompact_Icc.of_isClosed_subset`.
6. **`show … `** para desdobrar os campos de `exModel`: é defeq, deve passar.
   **`isOpen_Ioi.interior_eq`** + `norm_num`.
7. **Avisos (não erros):** variáveis não usadas (`hunique` e outras) nos lemas `gap_*`.

## Restrições respeitadas

- Nada foi editado em `../formal-economics`. O `.claude/settings.local.json` local, que está
  fora do git, **nega** escrita lá.
- Definições originais intocadas. Hipóteses extras só aparecem na proposta alternativa
  sinalizada.
- Sem caminhos absolutos nem dados pessoais nos arquivos versionados.
