# 균일 양자 회로와 유한 제어 프로그램

[회로 주정리](OwfCommit/CircuitTheorems.lean)는 하나의 양자 안전 일방향함수로 고전 메시지만 쓰는 비트 커밋먼트를 구성하고, 그 커밋먼트로 모든 NP 관계에 대한 통계적 영지식 논증을 얻는다. 이 문서에서는 **무엇을 회로로 옮길 때 무엇이 같아야 하는지**를 설명한다. 암호학적 증명은 [증명 안내](ProofGuide.ko.md), 원고의 해당 절과 보조정리는 [대응표](../docs/ProofMap.ko.md)에서 찾을 수 있다.

회로로 옮긴 실행의 정확성과 영지식의 통계적 오차는 다음과 같이 구분한다.

* **프로그램과 그 구현 회로**의 작용은 정확히 같다. 측정 확률뿐 아니라 그 결과에 남은 양자 상태와 참조계를 비교한다.
* 검증자의 **실제 실행과 모의 실행**을 비교하면 추적 거리의 상계를 얻는다. 검증자와 문장 길이의 다항 상계를 고정하면 하나의 무시 가능한 함수가 모든 참 문장, 증인, 초기 결합 상태에 적용된다.

두 모형에서 균일성이란 모든 크기에 같은 유한 제어 프로그램을 쓴다는 뜻이다. 각 실행 경로에서 시간이 다항식으로 제한된다. 양자 게이트 집합은 H, T, X, CNOT, Toffoli와 그 역게이트다. 이 문서에서 QPT는 이 조건을 만족하는 양자 다항 시간 계산을 뜻한다. 개별 크기에 따라 주어지는 조언, 다른 게이트 집합 사이의 근사 오차, 양자 메시지나 기대 시간에 관한 가정은 여기에 들어가지 않는다.

## 정리에서 필요한 결론 찾기

```lean
import OwfCommit.CircuitTheorems

#check OwfCommit.CircuitTheorems.commitments_and_zk
#check OwfCommit.CircuitTheorems.Result.precomputed_verifier_and_both_readers
#check OwfCommit.CircuitConsequences.owf_iff_machine
#check OwfCommit.CircuitConsequences.security_for_public_length
```

[`CircuitTheorems.Result`](OwfCommit/CircuitTheorems.lean)의 `binding`은 길이별 회로 송신자에 대한 붕괴 결합성(collapse-binding)이다. `reuse.binding`은 매 라운드 같은 회로를 쓰는 경우, `fullCommitment.binding`은 작업선 측정 결과를 모두 읽을 수 있는 경우다. `arguments`에서 NP 관계를 고르면 그 관계의 그래프 환원기와 [`Argument`](OwfCommit/CircuitTheorems.lean)를 얻는다. `Result.soundness_with_preparation`은 거짓 문장과 사적 상태의 공동 생성부터 증명자의 마지막 호출까지 다룬다. `Argument.simulation`을 읽으면 한 검증자에 대해 어떤 시뮬레이터를 고르고 어느 비용을 상계하는지 알 수 있다.

[`uniform_decoder_for_all_relations`](OwfCommit/CircuitTheorems.lean)의 순서도 중요하다. 하나의 공개 기록 해독기를 먼저 고른다. 일방향함수와 NP 관계가 정해진 뒤에는 관계에 맞는 환원기 하나를 고르고, 시뮬레이터는 검증자에 따라 선택한다.

[질의별 동치 예제](checks/FramedInteraction.lean), [전체 대화 예제](checks/MonitoredSessions.lean), [측정값 전체를 쓰는 보안 실험](checks/FullReadoutSoundness.lean)은 이 결론들을 꺼내는 Lean 코드다.

## 모사가 필요한 방향

| 목적 | 변환 방향 | 비교 대상 |
| --- | --- | --- |
| 회로에 대한 일방향성 활용 | 유한 제어 역산기 → 회로 | [`FlaggedInverter.of_code`](OwfCommit/Circuits/Inverters/Flag.lean)가 함수값을 고정한 뒤에도 후보와 중단의 분포 전체를 보존한다. |
| 일방향성 가정의 동치 | 회로 → 유한 제어 역산기 | [`to_code`와 `law_iff`](OwfCommit/Circuits/Inverters/Flag.lean)를 거쳐 [`CircuitConsequences.owf_iff_machine`](OwfCommit/Circuits/OneWayness.lean)로 간다. 함수족과 출력 길이가 같다. |
| 회로 참가자에 대한 보안 | 회로 → 유한 제어 프로그램 | [송신자의 개봉 실험](OwfCommit/Circuits/Adaptive/Sender.lean), [문장 생성 및 증명자의 대화](OwfCommit/Circuits/Adaptive/Graph.lean), [검증자의 보유 상태와 참조계](OwfCommit/Circuits/Adaptive/Views.lean)를 각각 보존한다. |
| 정직한 실행의 효율성 | 고전 프로그램 → 균일 회로 | [`Honest`](OwfCommit/Circuits/Frontier/Honest.lean)는 입력, 난수, 메시지를 고정한 각 경로의 결과를 비교한다. [반복 비용](OwfCommit/Circuits/Frontier/HonestMeter.lean)도 포함한다. |
| 시뮬레이터의 효율성 | 검증자에 따라 고른 시뮬레이터 → 균일 회로 | [`Simulation.Physical`](OwfCommit/Circuits/Frontier/Simulation.lean)은 그 시뮬레이터의 작용을 참조계와 함께 구현하고 비용을 상계한다. |

[`machine_security_of_circuit_owf`](OwfCommit/Circuits/OneWayness.lean)는 가정의 동치를 이용해 [`Theorems.commitments_and_zk`](OwfCommit/Theorems.lean)을 호출한다. 반대로 [`of_machine_one_wayness`](OwfCommit/CircuitTheorems.lean)는 유한 기계 정리의 두 전제에서 출발해 회로 주정리를 얻고, 두 정리가 구성하는 프로토콜이 같음을 보인다.

## 입력을 받기 전에 생성하는 회로

1. [`CanonicalCircuit.Family d`](OwfCommit/Circuits/Uniform/CanonicalFamily.lean)의 한 생성기가 단항 `1ⁿ`을 받아 폭과 주소가 있는 게이트 목록을 끝까지 쓴다. 생성 시에는 함수값 `y`를 보지 않는다. `y`는 0번 선부터 놓고 나머지는 0으로 초기화한다. 전체를 계산 기저에서 측정한 뒤 처음 `n`비트를 답으로 읽는다. 입출력은 겹칠 수 있고, 별도의 헤더나 동전 테이프를 입력하지 않는다. `Family.polynomial`은 폭과 게이트 수의 합이 다항식으로 제한됨을 도출한다.
2. [고전 생성기](OwfCommit/Circuits/Turing/MathlibTMEquivalence.lean)는 Mathlib의 `Turing.TM0`, 유한 상태, `Option Bool` 테이프를 쓴다. 시간 안에 정지하고 헤드부터 오른쪽의 테이프가 출력과 일치해야 한다. `external_iff_direct`는 이 조건을 외부 정의로 풀어 쓰고 가변 길이 출력을 갖는 균일 NAND 계산과 양방향으로 비교한다. `machine_iff`와 `transduces_iff`에는 입력 길이의 다항 상계가 필요하다. `unary_iff`에서는 자동으로 충족된다. [두 NAND 배치의 변환](OwfCommit/Circuits/Turing/MathlibTMNetworks.lean)도 같은 생성 조건을 쓴다.
3. 양자 회로의 의미와 [측정](OwfCommit/Frontier/Basic.lean)은 CSLib Frontier의 `Cslib.Quantum.Circuit`과 `Circuit.measure`다. [유한 집합](OwfCommit/Circuits/Frontier/Alphabet.lean)은 H, T, X, CNOT, Toffoli 및 각각의 역게이트로 고정했다. 허용된 게이트의 선은 서로 다른 임의의 주소로 놓을 수 있다. 회로의 정의와 출처는 [CSLib 사용 설명](third_party/cslib-frontier/README.md)에 있다.
4. [직렬화와 역직렬화](OwfCommit/Circuits/Uniform/CanonicalBytes.lean)의 `checked_bytes_iff`는 회로족과 단항 입력에서 생성하여 검사에 통과하는 비트열을 비교한다. `Family.execute_serialized`는 복원한 회로의 답 분포를, `serialized_injective`는 원래 자료의 유일성을 보인다. [문법과 주소 검사](OwfCommit/Circuits/Uniform/CanonicalBytesValidation.lean) 및 입출력 폭 확인의 **판정** 비용도 잘못된 입력을 포함해 다항식이다. [일반 출력기](OwfCommit/Circuits/Uniform/CanonicalRepair.lean)는 `n`비트 답을 요구하고 잘못된 기술을 실패로 센다.

`d(n)`을 생성하는 조건 `Width d`는 `Evaluated.width`로 얻는다. 길이 `n`의 0으로 채운 문자열을 평가해 출력 폭을 알 수 있기 때문이다. [포트 재배치](OwfCommit/Circuits/Uniform/CanonicalReserve.lean)는 임시 레지스터로 옮겼다가 다시 읽는 과정의 측정 분포를 보존한다. 입력 또는 출력이 빈 경우도 포함한다.

### 중단을 보존하는 등식과 난해성의 동치

[`Flagged`](OwfCommit/Circuits/Inverters/FlagRead.lean)는 측정된 첫 비트가 참일 때 다음 `n`비트를 반환하고 거짓이면 `none`을 반환한다. [`law_iff`](OwfCommit/Circuits/Inverters/Flag.lean)는 모든 `n,y`에서 `Option (Bits n)` 위의 **분포 전체**가 일치하는 두 구현을 양방향으로 준다. `adaptive_law_iff`도 같은 기준으로 측정이 있는 역산기를 다룬다. [포트 변환 비용](OwfCommit/Circuits/Inverters/FlagReserve.lean)은 원래 게이트 수에 $3d(n)+3(n+1)$을 더한 값이다.

항상 `n`비트를 내는 유효한 회로로 중단을 없애면 원래 실패했던 시도에서 원상이 나올 수 있다. 이때 `total_iff`로 옮기는 것은 **모든 역산기에 대한 난해성**이다. 이 구분은 생성기가 임의의 비트열을 출력할 때도 중요하다.

* [`FlaggedInverter.Printed.complete`](OwfCommit/Circuits/Inverters/FlagRepair.lean)는 플래그 방식에서 유효한 테이프를 그대로 두고 무효한 테이프를 항상 중단하는 유효한 회로로 바꾼다. 검사와 교체는 함수값을 적재하기 전에 끝난다. `exact_law`와 `adaptive`로 이 출력기와 유한 제어 기계, 측정과 제어를 쓰는 역산기가 표현하는 분포가 정확히 일치한다. [`owf_iff_flagged_printers`](OwfCommit/Circuits/OneWayness.lean)는 이 방식의 가정과 회로 가정을 비교한다.
* [`FlaggedInverter.Printed.machine`](OwfCommit/Circuits/Inverters/FlagOrdinary.lean)은 일반 출력기를 기계로 옮긴다. 유효한 테이프는 원래의 답을 `some`으로 감싸고 무효한 테이프는 `none`만 낸다. 이렇게 정한 분포와 모든 함수족에서의 성공확률을 함께 보존한다.
* [`of_candidate_printers`, `of_flagged_printers`, `of_flagged`](OwfCommit/Circuits/Consequences.lean)는 각각 일반 출력기, 플래그가 있는 출력기, 유효한 플래그 회로에서 시작한다. `of_existence`는 평가기가 실패할 수도 있는 일방향함수의 존재 가정을 정규화하므로 이 경우에는 길이 함수와 함수족이 바뀔 수 있다.

### 가역 평가와 제어

[`CircuitOracle.access`](OwfCommit/Circuits/Simulation/Oracle.lean)는 고전 평가기로부터 $|x,z\rangle \mapsto |x,z\oplus f_n(x)\rangle$와 그 제어 회로를 만든다. [원고](../paper/sections/preliminaries.tex)는 제어형을 순방향 호출 두 번으로 설명한다. Lean은 제어 비트가 0이면 0을, 1이면 $f_n(x)$를 출력하는 [마스크 계산](OwfCommit/Circuits/Simulation/OracleControl.lean)을 회로로 옮긴다. `controlled_joint`는 두 제어값 사이의 비대각 성분까지 보존한다. [논리 연산의 자기수반성](OwfCommit/Circuits/Simulation/OracleUnitary.lean)과 회로를 실행한 뒤 0으로 초기화했던 작업선이 다시 0으로 돌아온다는 사실은 별개의 명제다.

## 측정 뒤 다음 연산을 고르는 참가자

[원본 명령](OwfCommit/Circuits/Control/DeferStep.lean)은 기저 측정, NAND 결과의 저장, 한 기록 비트로 조건을 건 게이트열을 허용한다. 같은 비트를 NAND의 두 입력으로 쓸 수 있다. 각 기록 칸은 처음에 0이고 한 번만 쓴다. [생성 조건](OwfCommit/Circuits/Control/Feedforward.lean)은 한 TM0가 프로그램을 쓰고 다른 TM0가 고전 입력과 원본 기록을 읽는다는 조건이다. [디코더](OwfCommit/Circuits/Control/FeedforwardDecode.lean)는 주소, 중복 기록과 뒤에 덧붙인 비트도 검사한다.

[측정 지연](OwfCommit/Circuits/Control/Defer.lean)은 데이터 `q`개와 기록 `s`개에 보조 선 두 개를 더한다. 각 기록별 행렬 성분이 원래 측정 경로의 성분과 위상까지 일치한다. [측정 결과와 사후 상태](OwfCommit/Circuits/Control/DeferAction.lean) 및 [후속 연산](OwfCommit/Circuits/Interactions/ContinuationAction.lean)을 연결하므로 확률이 0인 가지에서도 사후 상태를 정규화할 필요가 없다. 제어 게이트열에는 길이의 66배 상계가 있다. [고정된 게이트 배치](OwfCommit/Circuits/GateLists/Gates.lean)의 비용도 세며, 가능한 모든 이력을 열거해서 미리 주는 조건은 없다.

[`FrontierCircuit.Device`](OwfCommit/Circuits/Frontier/Device.lean)는 단항 크기에서 두 NAND 회로를 생성한다. 첫 회로는 요청에 따라 게이트를 지정하고 둘째는 측정 결과를 읽는다. 고전 메시지만 전송하고 측정하지 않은 사적 레지스터를 다음 호출에 넘긴다. 이 장치의 표현 가능성과 유한 제어 기계와의 실험 비교를 따로 증명했다. `binding_machine_iff`는 라운드 수가 다항식인 비트 프로토콜에 적용된다.

| 역할 | 직접 정의한 입력과 보존 정리 |
| --- | --- |
| 송신자 | [`Family`](OwfCommit/Circuits/Adaptive/SenderFamily.lean)의 두 TM0는 매개변수와 다항 길이로 제한한 요청 접두부를 받는다. [`compile`](OwfCommit/Circuits/Adaptive/Sender.lean)은 모든 `live` 조건에서 중단, 보유 상태, 기록, 수신자 동전을 포함한 분포 및 두 도전의 점수를 보존한다. [`Implementation.full_joint`](OwfCommit/Circuits/GateLists/Label.lean)는 개봉 라벨을 가역적으로 계산하고 작업 공간을 지운다. |
| 거짓 문장 생성기 | [`Source.FalseOnly`](OwfCommit/Circuits/Adaptive/Source.lean)는 원본 측정에서 확률이 양수인 모든 결과에 대해 증인이 없음을 요구한다. 문장과 사적 상태를 함께 생성한다. [`false_iff`](OwfCommit/Circuits/Adaptive/SourceLawInstalled.lean)는 이 조건을 양방향으로 보존한다. |
| 대화하는 증명자 | [`Prover`](OwfCommit/Circuits/Adaptive/GraphFamily.lean)는 생성 직후의 양자 데이터를 받는다. [`paths_eq`](OwfCommit/Circuits/Adaptive/GraphCongr.lean)가 접두부별 상태를, [`experiment`](OwfCommit/Circuits/Adaptive/Graph.lean)가 문장 생성과 대화를 합친 실험을 보존한다. [`worst_case`](OwfCommit/Circuits/Adaptive/GraphCost.lean)는 지지집합의 실행마다 실제 문장의 그래프 변환 시간, 호출 수와 각 호출의 측정 경로 비용을 포함한다. |
| 검증자 | [원본 질의 규격](OwfCommit/Circuits/Adaptive/VerifierSource.lean)은 정해진 다항 길이 한도를 넘거나 사적 차원이 2의 거듭제곱이 아니면 상태를 보존하고 응답을 내지 않는다. [`repeated`와 `joint`](OwfCommit/Circuits/Adaptive/Views.lean)는 반복 실행 뒤 사적 상태와 참조계의 결합을 보존한다. [`source_and_target`](OwfCommit/Circuits/Adaptive/Verifier.lean)은 원본과 구현의 비용을 함께 보인다. |
| 시뮬레이터 | [`Security.circuit`](OwfCommit/Circuits/Adaptive/Views.lean)은 검증자에 따라 한 회로 생성 절차를 선택한다. 같은 절차가 각 참 문장의 모든 증인, 초기 보조 상태와 참조계에 적용된다. 입력 길이 상계에 따른 무시 가능한 오차를 사용한다. |

### 호출마다 초기화하는 작업 큐비트

[`FreshAncilla.Family`](OwfCommit/Circuits/Ancillas/Family.lean)는 보유하는 사적 레지스터와 매번 0으로 초기화하는 작업 공간을 구분한다. 첫 TM0는 고전 질의에서 물리적 폭과 명령을 쓴다. 둘째 TM0는 작업 공간의 마지막 측정값과 중간 측정·NAND 기록으로 답을 작성한다. [송신자의 결합성](OwfCommit/Circuits/Ancillas/Sender.lean), [증명자의 `supported`, `history_eq`, `experiment`](OwfCommit/Circuits/Ancillas/Graph.lean)와 [접두부별 비용](OwfCommit/Circuits/Ancillas/GraphCostPrefix.lean)이 이 모형에도 적용된다. `supported`는 확률이 양수인 문장에 대한 거짓 조건을 양방향으로 옮긴다.

[검증자의 `forward`와 `reverse`](OwfCommit/Circuits/Ancillas/ReachPublic.lean)는 매 호출의 상태를 다음 호출에 넘기며 실제 대화 전체를 비교한다. 전자는 주어진 비트 프로토콜에서 이 검증자를 `Device`로 옮긴다. 후자는 구성한 프로토콜의 통신량 상계에서 모든 라운드에 쓸 하나의 다항식을 정해 반대 방향으로 옮긴다. 관찰자가 기록을 유지하는 경우에도 [기록별 비정규화 결합 상태](OwfCommit/Circuits/Ancillas/Events.lean)가 일치한다.

[`Coin.strict_one`](OwfCommit/Circuits/Ancillas/CoinStrict.lean)은 같은 사적 차원에서 **모든 질의와 후속 처리에 대해 일치하는 장치들의 집합**을 비교한다. 임시 큐비트가 하나면 사적 차원 1에서도 공정한 동전을 만들 수 있다. 이 포함 관계만으로 특정 프로토콜에서 도달하는 실험의 보안 격차를 주장할 수는 없다.

## 길이만으로 회로를 생성하는 방법

[`Static.Family`](OwfCommit/Circuits/Printing/Family.lean)의 생성기는 단항 길이 $1^N$을 받아 두 폭과 CSLib 회로의 게이트 목록을 쓴다. $N$은 부호화한 공개 입력 $v$의 길이다. 사적 입력을 첫 $p(v)$개 선에 놓고, 데이터 포트에서 남는 선은 0으로 초기화한다. 그 뒤에 $v$를 계산 기저로 적재하고, 끝에는 0으로 초기화된 작업선을 둔다. 전부 실행한 다음 첫 $p(v)$개를 남긴다. 용도에 따라 그 뒤의 선을 측정하거나 버린다. 회로마다 게이트 집합, 최악 시간과 회로 크기, 하나의 TM0가 모든 길이에 쓰인다는 균일성 조건이 있다.

### 단일 호출의 동치가 보장하는 것

[`dynamic_iff_by_length`](OwfCommit/Circuits/Printing/Equivalent.lean)는 같은 채널족 $T$에 대한 두 조건을 비교한다.

* `Dynamic T`에서는 다항 시간 고전 기계가 공개 입력 **값**을 읽고 그때 사용할 게이트 목록을 쓴다.
* `ByLength T`에서는 길이에 맞는 회로가 이미 정해져 있고 $v$를 기저 상태로 받는다.

두 조건은 모든 $v$, 참조 차원 $r$, 사적 입력과 참조계의 결합 연산자에 대해 정확히 동치다. $p(v)$는 입출력에서 같은 외부 사양이다. 이 등식만 이용할 때에는 $p$를 계산하는 기계를 요구하지 않는다. 실제 보안 실험에서는 별도로 폭 생성과 포트 적합성을 확인한다.

[정방향](OwfCommit/Circuits/Printing/Compile.lean)은 시간에서 얻은 공통 다항 상계로 배치를 고정한다. 고전 계산과 게이트 선택을 미리 생성한 제어 회로로 구현하고 [사용하지 않는 작업선의 부분 추적](OwfCommit/Circuits/Printing/Padding.lean)을 확인한다. [역방향](OwfCommit/Circuits/Printing/Reverse.lean)은 공개 비트가 1인 자리에 X를 가해 입력을 만들고 원래 회로를 뒤에 붙인다. 측정값별 크라우스 행렬의 등식은 합을 취해 채널을 비교하기 전에 얻는다. 단일 채널의 동치만으로는 고전 출력이나 여러 호출에 걸친 기록이 같음을 알 수 없으므로 다음 등식을 추가한다.

### 측정과 다음 호출이 있는 경우의 양방향 정리

[`CircuitTheorems.commitments_and_zk`의 `ports`](OwfCommit/CircuitTheorems.lean)는 일방향성 가정 없이 [`exact_interactive_simulation`](OwfCommit/Circuits/Printing/Bridge.lean)만으로도 얻는다. 공개 크기를 $r$, 질의를 $u$, 사적 큐비트 수를 $q$라고 하자. [`Stack`](OwfCommit/Circuits/Printing/Stack.lean)은 유한 제어 기계 두 대로 회로를 불러오고 측정한 뒤 결과를 판독한다. [`Adaptive`와 `Fixed`](OwfCommit/Circuits/Printing/Dialogue.lean)는 각각 중간 측정과 고전 제어가 있는 프로그램, 마지막에 한 번 측정하는 길이별 고정 회로다. 모두 같은 보고값과 보유 상태에 대한 후속 계산을 명세로 받는다.

* [`stack_iff`](OwfCommit/Circuits/Printing/Stack.lean)와 [`framed_iff`](OwfCommit/Circuits/Printing/Dialogue.lean)에서는 세 모형에 똑같이 $1^r0\,1^{|u|}0\,u$를 준다. $|u|$는 $r$의 다항식으로 제한되고, $q$를 그 입력에서 다항 시간에 계산할 수 있어야 한다. 고전 판독기에는 요청 뒤에 측정값을 이어 붙인다. [경계 판독](OwfCommit/Circuits/Printing/Frame.lean)과 [실제 판독기 구성](OwfCommit/Circuits/Printing/Extract.lean)도 증명에 들어 있다.
* [`verifier_query_iff`](OwfCommit/Circuits/Printing/Character.lean)는 검증자의 실제 질의에 적용된다. 유한 제어 기계는 원래 질의 $u$를 그대로 받는다. 회로에는 크기와 길이를 붙인다. 원래 질의에 이진수 필드가 있으므로 $r$을 $|u|$의 다항식으로 가정하지 않는다. 회로 크기와 게이트 목록은 $r+2|u|+2$가 결정한다. [`Verifier`](OwfCommit/Circuits/Printing/Verifier.lean)는 두 길이를 붙이는 `.framed`, 원래 입력만 쓰는 `.direct`, 크기에 맞추어 길이를 고정하는 `.padded`를 허용한다.
* [`Clean.raw`](OwfCommit/Circuits/Printing/Raw.lean)와 [`Clean.lifted`, `Clean.zero`](OwfCommit/Circuits/Printing/ExactRows.lean)는 컴파일러의 모든 여분 선을 측정해도 원래 결과마다 대응하는 크라우스 행렬이 하나씩 있고 그 밖의 행렬은 영행렬임을 보인다. 후속 계산이 선형일 필요는 없다. [`Clean.correspond`](OwfCommit/Circuits/Printing/Correspond.lean)에서 확률이 0인 가지에 값이 생기지 않도록 $K(y,0)=0$을 요구한다.
* [`Copy.faithful`](OwfCommit/Circuits/Printing/CopyLaw.lean)은 원래 문장 생성기를 [`Origin`](OwfCommit/Circuits/Printing/Origin.lean)으로 옮긴다. 실제 첫 요청은 자체적으로 경계를 읽을 수 있다. 한 번 고른 회로족과 판독기가 모든 관계에 대해 거짓 문장 조건을 보존한다. [`Copy.Matches.joint`와 `law`](OwfCommit/Circuits/Printing/CopyJoint.lean)는 문장과 정규화된 사적 상태를 묶은 분포, 거짓 문장만 생성하는 실험의 표본 분포가 각각 같음을 증명한다.
* [`Argument.guarded_verifier`](OwfCommit/CircuitTheorems.lean)는 유한 제어 검증자와 질의 길이 한도를 받는다. [`framed_of_program`](OwfCommit/Circuits/Printing/VerifierIff.lean)이 만든 회로족을 모든 라운드에 쓴다. 이 경우 라운드마다 입력 길이가 달라지면 회로족에서 고르는 게이트 목록도 달라질 수 있다. [`Implements.actual_eq`](OwfCommit/Circuits/Printing/ProgramView.lean)가 실제 사적 출력과 참조계, 별도 기록 통계량을 정확히 일치시키므로 [`Common`](OwfCommit/Circuits/Printing/Common.lean)에서는 같은 모의 상태와 오차를 양쪽에 쓴다.

### 보안 실험의 참가자를 회로로 주는 경우

| 대상 | 주어진 장치와 증명한 등식 |
| --- | --- |
| 커밋먼트 송신자 | [`Sender`](OwfCommit/Circuits/Printing/Sender.lean)는 단항 크기와 미리 정한 다항 길이까지의 질의를 받는다. 작업선 측정값을 붙여 고전 판독기를 부를 때도 같은 한도가 적용된다. 회로의 행렬에서 직접 만든 [`game`의 등식](OwfCommit/Circuits/Printing/Game.lean)은 준비 채널, 중첩을 보존하는 개봉 라벨, 이진 판정까지 보존한다. 모든 중단 규칙에서의 두 점수가 같으므로 차이도 같다. |
| 거짓 문장 생성기 | [`Origin.FalseOnly`](OwfCommit/Circuits/Printing/Origin.lean)는 실제 측정값 $b$의 확률이 양수이면 그 출력 문장에 증인이 없다는 조건이다. `weight`는 확률을, `retained`는 그 확률을 곱한 사후 상태를 비교한다. [`generate_eq`](OwfCommit/Circuits/Printing/Sample.lean)는 출력과 사적 상태를 같은 측정으로 정하는 생성기 전체의 등식이다. |
| 대화하는 증명자 | [`Prover.strategy_eq`](OwfCommit/Circuits/Printing/Prover.lean)는 생성기와 후속 참가자가 같은 사적 폭을 쓰는 경우다. `program`은 환원기와 프로토콜을 고르기 전에 유한 프로그램 하나를 선택한다. 처음 표본과 각 접두부에서의 중단 또는 생존 상태, 최종 수락 확률을 보존한다. |
| 검증자 | [`Verifier.act_eq`](OwfCommit/Circuits/Printing/Verifier.lean)는 측정된 접미부 전체를 고전 판독기에 준다. 사적 차원이 맞지 않거나 미리 정한 입력 한도를 벗어나면 응답을 내지 않고 상태를 유지한다. [`round`, `repeated`, `joint`](OwfCommit/Circuits/Printing/Games.lean)가 라운드에서 참조계를 포함하는 실험까지 연결한다. |

[공통 비용 증명](OwfCommit/Circuits/Printing/Panel.lean)은 TM0 실행의 입력·출력 길이, 실제 정지 시점의 상계, 게이트별 조회와 양자 실행을 함께 다룬다. [송신자의 한 세션](OwfCommit/Circuits/Printing/SenderCost.lean)에서는 수신자가 중단하는 시점을 임의로 둔다. [증명자의 요청열](OwfCommit/Circuits/Printing/ProverCost.lean)은 영 상태에서 출발해 문장과 보유 상태를 함께 결정한 실제 결과와 연결한다. [검증자의 각 경로](OwfCommit/Circuits/Printing/TraceCost.lean)에서는 같은 호출에서 회로 입력을 적재할 공간까지 작업선 수에 포함된다. 길이가 붙은 입력을 만드는 기계와 그 입력에서 측정값을 읽는 기계의 비용을 매번 더한다. [여러 번 시도하는 비용](OwfCommit/Circuits/Printing/Attempts.lean)은 같은 사적 메모리를 이어서 써도 시도 횟수에 선형이다.

[반대 방향의 `Realizes`](OwfCommit/Circuits/Printing/Adaptive.lean)는 중간 측정과 고전 제어를 명시한 유한 프로그램의 호출 하나을 길이별로 고정된 게이트 목록으로 옮긴다. 이때 작업선, 측정 이력과 두 보조 비트를 구분한다. [실제 측정값의 지지집합](OwfCommit/Circuits/Printing/False.lean)을 확인하므로, 사용하지 않는 결과에 대해 문장을 어떻게 읽느냐가 거짓 문장 조건에 영향을 주지 않는다.

### 대화가 시작하기 전에 게이트 목록을 고정하는 경우

[`Advance`](OwfCommit/Circuits/Printing/Advance.lean)는 공개 크기 $r$의 단항 표현을 받아 데이터 폭, 작업 폭과 실제 게이트 목록을 인쇄하는 Mathlib TM0를 요구한다. [`fixed_lists`](OwfCommit/Circuits/Printing/Lists.lean)는 비트 송신자와 그래프 증명자의 첫 회로 및 후속 회로, 검증자의 고정 길이 형식에 이 명제를 증명한다. `Before`에 구체적인 양화 순서가 나온다.

* **송신자와 그래프 증명자**는 $r=n$이다. 초기화와 그 뒤의 호출에 각각 게이트 목록을 하나씩 정한다. 같은 $n$에서 후속 목록은 라운드 번호와 질의 길이에도 영향을 받지 않는다. 입력이 달라지면 제어와 측정 결과가 달라질 수 있다. [`Box.same_circuit_at_parameter`](OwfCommit/Circuits/Printing/Lists.lean)은 임의의 두 질의에 대해 선 수와 회로의 쌍이 같음을 증명한다.
* **검증자**는 [입력 크기](OwfCommit/Simulation/SimulatorCost.lean) $r=n+h+\lceil\log_2 d\rceil+1$을 쓴다. $h$는 정점 수, $d$는 사적 공간 차원이다. [`Form.by_size`](OwfCommit/Circuits/Printing/Form.lean)는 크기 $r$별 목록을 쓰는 `.padded` 형식을 다룬다. [`Verifier.unguarded`](OwfCommit/Circuits/Printing/Original.lean)는 하나의 유한 기계가 임의의 프로토콜에서 검증자 회로와 같은 작용을 함을 보인다. 반대로 [`traffic_for`](OwfCommit/Circuits/Printing/Traffic.lean)는 실제로 도달하는 질의가 차지하는 공간을 계산한다. 정직한 구현과 메시지 상계가 있는 프로토콜에서 유한 기계에 별도의 길이 제한을 더하지 않아도 된다. [`at_clock`](OwfCommit/Circuits/Printing/Traffic.lean)이 여기서 구성한 프로토콜에 대한 결과다.
* **부호화**는 $L=c(r+1)^k+2$와 한도까지 읽은 질의 $w$를 사용한다. [`Window.length`](OwfCommit/Circuits/Printing/Window.lean)에 따르면 $1^r0\,1^{|w|}0\,w\,1^{2(L-|w|)}$의 길이는 $r+2L+2$이다. [`Sized.recode`](OwfCommit/Circuits/Printing/Sized.lean)는 측정 결과까지 붙은 테이프에서도 이 부호를 양방향으로 변환한다. 검증자의 유효한 질의는 원래부터 $L-2$ 이하이므로 손실이 없다.

**판독기와 사적 상태.** [`Window.Box.answer`](OwfCommit/Circuits/Printing/Box.lean)의 관찰 한도는 송신자와 그래프 증명자의 계산 규칙이다. 한도를 채우면 판독기의 측정값 칸을 0으로 표시한다. 질의가 임의로 길어져도 유한 기계가 입력 테이프 하나에서 읽을 수 있는 부분을 그대로 모사하기 위해서다. [`Covers.full`](OwfCommit/Circuits/Printing/Realize.lean)은 그 경계에서 부가 정보가 답을 바꾸지 못함을 보인다. 그래프 증명자는 측정 비트를 그대로 쓰고 비트 송신자는 기저 번호를 쓴다. 회로에서 기계로 옮길 때 비트 송신자의 측정값에 [상위 1비트](OwfCommit/Circuits/Printing/MarkerMatrix.lean)를 더하면 전체 너비 $m$의 원래 작업선에 대한 부호가 항상 $2m+7$비트다. [`read_code`](OwfCommit/Circuits/Printing/Decode.lean)는 이 구분법과 잘라 읽는 경우를 함께 다룬다. 참조계를 포함한 [결과별 작용](OwfCommit/Circuits/Printing/Rows.lean), [보유 상태와 이진 판정](OwfCommit/Circuits/Printing/Kept.lean)도 보존한다.

| `CircuitTheorems.commitments_and_zk`의 결과 | 읽을 정리 |
| --- | --- |
| `sources` | [`Origin.experiments_iff`와 `false_samples_iff`](OwfCommit/Circuits/Printing/BootIff.lean)는 성공과 실패를 포함한 원래 유한 기계의 문장 및 보유 상태의 결합분포를 회로와 양방향으로 비교한다. 첫 호출만 이 회로를 쓰고 이후에는 유한 제어 장치를 쓸 때는 [전략의 등식](OwfCommit/Circuits/Printing/Prepared.lean)도 얻는다. |
| `fixed`, `reuse` | [`SameOpening`](OwfCommit/Circuits/Printing/FixedBit.lean)은 수신자의 모든 공개 중단 규칙에서 남은 상태와 두 점수를 보존한다. [`binding_iff`](OwfCommit/Circuits/Printing/BitSupport.lean)는 라운드 수가 다항식으로 제한되는 프로토콜에 적용한다. [`Physical`](OwfCommit/Circuits/Printing/FixedSecurity.lean)은 중첩을 보존하는 개봉 라벨을 별도로 구현한다. |
| `fixed`, `arguments`에서 얻는 `Argument.reused` | [`SameGames`](OwfCommit/Circuits/Printing/Station.lean)는 거짓 문장과 상태의 결합분포 및 각 표본에서 모든 대화 접두부의 분포를 보존한다. [`sound_iff`](OwfCommit/Circuits/Printing/SameGames.lean)는 같은 환원기와 프로토콜에 대한 건전성 동치다. |
| `sessions`, `lists`, `Result.precomputed_verifier` | [라운드 작용의 동치](OwfCommit/Circuits/Printing/RoundLaw.lean)는 외부의 임의의 유한 기록기를 포함한다. [`Sessions.actual_eq`](OwfCommit/Circuits/Printing/SessionView.lean)는 유한 제어 검증자의 실제 실행과 고정 회로의 실행을 비교한다. [`Shared`](OwfCommit/Circuits/Printing/Shared.lean)는 모든 증인, 보조 상태와 기록 통계량에 같은 시뮬레이터와 오차를 적용한다. |

[패딩·라벨·판독기의 실제 계산 비용](OwfCommit/Circuits/Printing/BoxCost.lean), [중단을 허용하는 비트 세션](OwfCommit/Circuits/Printing/FixedBitCost.lean), [문장과 연결된 증명자 기록](OwfCommit/Circuits/Printing/StationCost.lean)을 각각 제한한다. [입력 부호화 예제](checks/ReadoutFormats.lean), [보안 실험 예제](checks/FixedCircuitGames.lean), [대화 전에 인쇄한 목록 예제](checks/PrecomputedGateLists.lean)에서 정리를 꺼내는 코드를 확인할 수 있다.

### 질의가 한도를 채워도 측정 결과를 모두 읽는 경우

송신자나 증명자가 공개 질의의 앞 $L(n)$비트만 읽더라도 자신의 측정 결과는 전부 읽을 수 있다. [별도 관측 테이프](OwfCommit/Circuits/Printing/FullReadout.lean)의 동작은 공개 입력을 잘라 넣은 뒤 같은 게이트 목록을 실행하고, 작업선에서 측정한 $h$를 그대로 `B.out`에 주는 것이다. [단일 테이프의 판독 규칙](OwfCommit/Circuits/Printing/Mask.lean)은 관측기의 고전 전처리로 실현할 수 있다. [항등 회로 예제](checks/FullReadoutBoundary.lean)에서 질의 `00`이 한도 2를 채우면 두 규칙은 같은 측정값을 얻고도 참을 출력할 확률이 각각 1과 0이다. 따라서 반대 방향에서 회로를 다시 구성해야 한다.

1. [관측기 출력과 응답 크기](OwfCommit/Circuits/Printing/Widths.lean)를 먼저 구한다. `responses hf`는 모든 수신자 동전, 이전 대화와 새 메시지에 대한 수신자 응답 길이를 하나의 다항식으로 제한한다. 상대가 보내는 임의의 메시지 길이에는 조건을 추가하지 않는다.
2. 비트 실험은 [중단시키지 않고 도달하는 상태](OwfCommit/Circuits/Printing/LiveOpening.lean)에서만 비교해도 모든 공개 중단 규칙에서 같은 결론을 얻는다. [라벨 질의의 길이](OwfCommit/Circuits/Printing/BitWidth.lean)는 중첩된 개봉에 사용 가능한 **모든** 기저 번호를 포함해 계산한다.
3. 그래프 실험에서는 [정점 수, 간선별 대화 표와 제어 상태의 크기](OwfCommit/Circuits/Printing/JourneyWidth.lean)를 이용한다. [대화의 귀납](OwfCommit/Circuits/Printing/JourneySteps.lean)은 양의 확률로 도달한 각 단계에서 이 크기 조건을 유지한다. [`journey`](OwfCommit/Circuits/Printing/Journey.lean)는 같은 초기 문장 및 사적 상태에서 출발하는 실행을 비교한다.
4. 위 상계보다 큰 $K(n)$을 골라 [더 큰 회로를 생성](OwfCommit/Circuits/Printing/Broaden.lean)한다. 그 회로는 원래대로 $L(n)$까지 읽은 입력을 다시 만들고 모든 측정값을 복구한다. 해당 실험에서 생기는 질의는 항상 $K(n)$보다 짧다. [`Compares`](OwfCommit/Circuits/Printing/Extend.lean)는 이 구간의 각 질의에서 출력과 임의의 참조계를 포함한 양자 작용을 보존한다. 긴 입력이 원래 한도에 닿는 것은 허용한다.

| 얻는 결론 | 양화 범위 |
| --- | --- |
| [`full.openings`, `full.binding`](OwfCommit/Circuits/Printing/FullReadoutSecurity.lean) | [같은 송신자 변환](OwfCommit/Circuits/Printing/FullReadoutBit.lean)으로 모든 크기와 공개 중단 규칙의 보유 상태 분포, 두 개봉 점수와 결합성을 비교한다. |
| [`full.original`, `full.histories`, `full.sound`](OwfCommit/Circuits/Printing/FullReadoutSecurity.lean) | [거짓 문장만 생성하는 전략](OwfCommit/Circuits/Printing/FullReadoutPlays.lean)을 다룬다. 회로에서 유한 기계로 갈 때는 환원과 프로토콜을 먼저 고른다. 초기 표본마다 실제 반복 상한 이내의 **모든** 접두사와 최종 수락 분포가 일치한다. 유한 기계에서 회로로 갈 때는 `full_reader_of_finite`가 모든 환원과 프로토콜에 대해 한꺼번에 성립한다. |
| [`fullCommitment`, `Result.precomputed_verifier_and_both_readers`](OwfCommit/CircuitTheorems.lean) | [비트 결합성과 NP 논증](OwfCommit/Circuits/Printing/FullReadoutSecurity.lean)을 같은 일방향성 가정에서 얻는다. 두 판독 규칙에서 같은 환원기, 검증자 관점과 기록 통계량을 쓴다. |

[회로와 관측기의 비용](OwfCommit/Circuits/Printing/FullReadoutCost.lean)은 모든 측정값에 대해 상계한다. 그래프 실험은 [실제로 읽은 질의의 분포](OwfCommit/Circuits/Printing/FullReadoutTrace.lean)를 측정값 전체를 읽는 규칙에서 직접 계산한다. [전체 비용](OwfCommit/Circuits/Printing/FullReadoutProverCost.lean)은 거짓 문장과 초기 상태를 함께 만든 측정 결과에 연결해 계산한다. 초기화부터 마지막 호출까지 매번 회로를 인쇄하는 비용을 넣어도 최악 다항 시간이다. 사용 예제는 [측정과 개봉](checks/FullReadout.lean), [접두사와 NP 논증](checks/FullReadoutSoundness.lean)에서 볼 수 있다.

## 검증자 관점과 공개 기록의 모의 실행

### 회로의 입력과 출력

1. [공개 요청](OwfCommit/Circuits/Printing/Request.lean)은 단항 $n$, 이진 사적 차원 $d$, 문장 $x$다. [환원에 필요한 그래프](OwfCommit/Circuits/Printing/GraphTable.lean)를 계산하고 [문장 레지스터](OwfCommit/Circuits/Printing/Loading.lean)를 준비한다. 증인, 초기 상태의 고전적 설명과 참조 차원은 주어지지 않는다.
2. 각 라운드의 작업 공간을 미리 할당한다. [`Block.exact`](OwfCommit/Circuits/Printing/Sequence.lean)는 사적 상태를 해당 구간으로 옮겨 라운드를 실행하고 다시 가져오면, 모든 부분 추적을 끝으로 미룰 수 있음을 보인다. 이 구성으로 [입력별 단일 회로](OwfCommit/Circuits/Printing/Observe.lean)를 얻고 위의 정방향 변환을 적용한다.
3. [`Machine.simulate`](OwfCommit/Circuits/Printing/Machine.lean)는 길이로 고른 회로와 공통 해독기를 사용한다. 헤더는 전체 공개 입력으로부터 기록 용량을 정하고, 차원 선택기는 사적 레지스터에 작용하지 않는 경우를 구분한다. [`Machine.timetable`](OwfCommit/Circuits/Printing/Clock.lean)은 회로 생성기를 매번 다시 실행하는 경우까지 포함한다.
4. [`Complete.joint`](OwfCommit/Circuits/Printing/Complete.lean)는 모든 결합 연산자에서 시뮬레이터의 채널과 그 회로 구현이 같음을 뜻한다. [`Close`](OwfCommit/Circuits/Printing/View.lean)는 이 회로의 출력과 실제 대화를 비교한다. 환원기와 검증자를 고른 뒤 시뮬레이터 한 대를 정한다. 문장 길이의 다항 상계마다 **하나의 무시 가능한 함수**가 모든 참 표본에 대해 기록의 모든 유한 통계량, 사적 출력, 참조계의 결합 상태 사이의 추적 거리를 제한한다.

### 검증자가 나중에 지우는 메시지

[원고의 영지식 증명](../paper/sections/zero_knowledge.tex)은 검증자의 최종 메모리와 별도의 공개 기록을 함께 다룬다. 메시지를 지운 검증자의 최종 상태에서 그 메시지를 알아낼 수 없는 경우에도, 실행 중에 기록을 남기는 검증자를 구성할 수 있다. 다음 네 단계는 이 구별에 따른다.

1. **원래 상태에서 꺼낼 수 있는 정보.** [`Logs.retained`](OwfCommit/Transcripts/Simulation/Basic.lean)는 보관된 필드를 정확히 읽을 수 있으면 같은 시뮬레이터를 다시 쓸 수 있음을 보인다. 잘못 읽을 확률이 $e$ 이하인 경우 [`predicted_distance`](OwfCommit/Transcripts/Simulation/Approximate.lean)의 추가 오차는 추적 거리에서 $2\sqrt e$ 이하이다. [`erased_bit`](OwfCommit/Transcripts/Simulation/Recovery.lean)가 보이듯 동일하게 남은 상태만으로 임의의 소거 비트를 항상 복원할 수는 없다.
2. **별도의 기록기.** [`Terminal.Writer`](OwfCommit/Transcripts/Simulation/TerminalPublic.lean)는 각 라운드의 마지막 질의를 받는다. [기록용 장치](OwfCommit/Circuits/Transcript/Install.lean)는 원래 검증자에게는 원래 차원의 질의를 보여 주고, 새 레지스터의 라운드별 빈 칸에 공개 메시지와 정상 전달 또는 중단을 나타내는 정보를 가역적으로 쓴다. 검증자의 비공개 난수, 양자 데이터나 임의의 내부 계산 결과는 이 기록의 대상이 아니다.
3. **증인 없는 모의 실행.** [`TranscriptCircuit.exists_transcript_simulator`](OwfCommit/Circuits/Transcript/Basic.lean)은 기록기를 붙인 더 큰 장치에 그래프 시뮬레이터를 적용한다. [해독기](OwfCommit/Circuits/Transcript/SlotsNetwork.lean)는 실제로 도달하는 기록에서 정확한 목록을 읽는다. [`Accurate`](OwfCommit/Circuits/Transcript/Accurate.lean)의 실제 상태와 별도 기록을 포함한 실제 실험 사이의 등식은 정확하다. 실제 실행과 모의 실행의 추적 거리, 모의 결과의 해독 실패 확률에는 같은 무시 가능한 상계가 있다. [통계적 비교에 쓴 유한 표](OwfCommit/Transcripts/Simulation/Log.lean)를 시뮬레이터가 생성할 필요가 없다.
4. **공개 차원과 참조계.** [`PrivateDimension.complete`](OwfCommit/Circuits/PrivateRegisters/Complete.lean)는 세 종류의 [검증자](OwfCommit/Circuits/Transcript/Subject.lean)에 대해 사적 차원 $d$를 공개된 이진수로 받는다. $d=2^q$이면 기록기가 붙은 검증자를 그대로 쓴다. 나머지 차원에서는 원래 명세가 응답을 내지 않고 사적 상태를 유지한다. [`bypass_exact`](OwfCommit/Circuits/PrivateRegisters/Physical.lean)는 이 경우 사적 레지스터를 건드리지 않고 차원 1의 보조 장치로 남은 부분을 실행할 수 있음을 보인다. 참조계에 대한 접근은 필요 없다. [`no_width_only`](OwfCommit/Circuits/PrivateRegisters/Select.lean)의 예처럼 차원 3과 4는 같은 두 큐비트 폭을 가지므로 폭만으로는 두 처리를 구별할 수 없다.

[오차 정리](OwfCommit/Circuits/PrivateRegisters/Secure.lean)의 순서는 검증자와 문장 길이의 다항 상계를 먼저 정하고, 하나의 무시 가능한 함수를 고른 뒤 모든 참 문장, 증인, 사적 차원, 참조계와 초기 결합 상태를 비교하는 것이다. [사건별 등식](OwfCommit/Circuits/PrivateRegisters/Event.lean)은 확률 0인 사건도 다룬다. `online`, `full`, `decoded`, `post`를 통해 온라인 기록, 전체 목록, 유한 통계 및 사후 채널을 적용해도 같은 상계를 쓸 수 있다.

**시간 상계의 범위.** 시뮬레이터의 시간에는 회로 생성, 게이트 조회와 실행, 공개 기록 판독이 포함된다. 기록에서 임의의 통계량을 계산하거나 사후 채널을 적용해도 오차 상계는 유지된다. 해당 후처리까지 다항 시간에 끝난다고 하려면 그 연산의 시간 상계가 별도로 필요하다.

## 문자열의 공개 길이

[`CircuitConsequences.security_for_public_length`](OwfCommit/Circuits/Consequences.lean)는 **다항식으로 상계되는 모든 외부 길이열** $m$에 대해 같은 프로토콜의 정확성, 은닉성, 정직한 실행의 비용, 문자열 전체의 collapse-binding을 준다. 이때 송신자에게 첫 입력으로 $1^{m(n)}$을 주어도 된다. 길이열 자체를 계산할 수 있다는 가정은 없다.

* **길이를 스스로 생성할 때.** [원고의 문자열 따름정리](../paper/sections/assembly.tex)의 첫 번째 경우다. `StringCommitment.Efficient`는 보안 매개변수로부터 길이를 계산하는 시간도 포함한다. [`length_iff`와 `binary_iff`](OwfCommit/Circuits/Frontier/Strings.lean)는 이 조건을 단항 출력 기계의 존재, 또는 이진 값 계산과 값 자체의 다항 상계를 함께 요구하는 조건으로 바꾼다. $2^n$은 이진 표현을 쉽게 쓸 수 있어도 값이 너무 큰 예다. [`separation`](OwfCommit/Circuits/Honest/PublicLength.lean)은 반대로 $2n+1\le m(n)\le 2n+2$로 엄격히 증가하면서 생성 조건을 만족하지 않는 길이열을 준다.
* **외부에서 제공할 때.** [`Scheduled`](OwfCommit/Circuits/Honest/PublicLength.lean)의 비용에는 선택된 길이에 맞춰 실행하는 비용을 포함한다. [`Replay`](OwfCommit/Circuits/Security/QPTReplay.lean)는 길이와 정직한 테이프를 받아 한 회로족이 정확한 결과를 내는 조건이다. [`compile_preserves_law_and_gap`](OwfCommit/Strings/External/SignalGame.lean)은 초기 단항 입력이 있는 회로 송신자와 유한 제어 기계의 실험 분포와 개봉 점수가 같음을 보인다. [`binding_iff`](OwfCommit/Strings/External/SignalCircuit.lean)는 이 경우의 보안 결론을 양방향으로 옮긴다.

### 길이마다 생기는 부호 차이를 다루는 방법

생성 가능한 길이열마다 무시 가능한 상계가 존재해도 모든 길이에 공통인 상계가 바로 따라오지는 않는다. [`linear_scalar_example`](OwfCommit/Strings/External/BridgeEnvelopeScalar.lean)은 각 $n$에서 한 길이에만 1을 주고 다른 길이에는 0을 주는 수치 예다. 생성 가능한 길이열을 따라가면 결국 값이 0이 되지만, 매번 최댓값은 1이다.

실제 결합성 증명에서 길이별 격차를 부호 그대로 평균하면 양수 항과 음수 항이 상쇄될 수도 있다. [`LengthPool.binding`](OwfCommit/Strings/External/Universal.lean)의 출발점은 공개된 비트 프로토콜과 그 프로토콜의 단일 비트 결합성이다. 균일한 송신자 하나를 고정하고 모든 길이에 동시에 쓰는 단일 비트 실험을 실제로 구성한다.

1. [`positive`](OwfCommit/Strings/External/PositiveBase.lean)는 위치 $i$ 앞까지의 각 접두부 $y$에 대해 모든 개봉이 유효하고 현재 비트가 0인 부분을 선택한다. 이를 $P_y$로 쓰자. 최종 판정 연산자 $E$의 반사 $R=I-2E$를 거친 뒤 **현재 위치에서** 1로 유효한 부분 $T$만 고른다. 다른 위치들이 여전히 유효할 필요는 없다. 순수 상태에서 그 값은 $\Delta_i=\tfrac12\sum_y\lVert T R P_y\psi\rVert^2$이다. 혼합 상태와 고전 경로에 대해서는 선형으로 평균한다.
2. [반사와 보조 선 정리](OwfCommit/Strings/External/ReflectReference.lean), [두 경로의 교차항](OwfCommit/Strings/External/RailAlgebra.lean), [실제 개봉 점수](OwfCommit/Strings/External/ArmGap.lean)를 결합해 각 항이 음이 아닌 실험을 구현한다. [`gap_square`](OwfCommit/Strings/External/Positive.lean)는 길이 $\ell$인 원래 실험의 부호 있는 차이 $g$에 대해 $g^2\le 2\ell\sum_i\mathbb E\Delta_i$를 준다.
3. 생성 가능한 다항 상계 $U$를 골라 $M=2^{\lceil\log_2(U+1)\rceil}$로 둔다. $0$부터 $M-1$까지의 두 독립 추출값으로 위치 $i$와 [실제로 실행할 길이](OwfCommit/Strings/External/TailBase.lean) $\min(U,\max(i+1,j))$를 정한다. $i\ge U$이면 점수는 0이다. [`exists_bit_sender_for_all_lengths`](OwfCommit/Strings/External/Universal.lean)은 모든 $\ell\le U$에서 $g^2\le 2UM^2 g_B$를 준다. 여기서 $g_B\ge0$은 구성한 단일 비트 송신자의 차이다. 이 식에는 서로 다른 길이에서 얻은 부호의 상쇄가 없다.
4. [첫 입력까지 포함한 환원](OwfCommit/Strings/External/SignalBinding.lean)은 단항 입력값 $s$를 고르는 독립 추출을 하나 더 사용한다. [입력 한도를 넓혀](OwfCommit/Strings/External/SignalWiden.lean) 해당 입력을 보존하고, 모든 $s,\ell\le U$에 대해 $g^2\le 2UM^3 g_B$를 얻는다. 단일 비트 결합성과 다항식 손실로부터 결론을 얻는다.

[`simultaneous`](OwfCommit/Strings/External/SignalSimultaneous.lean)는 고정된 균일 송신자와 다항 상계 $G,L$에 대해 $s\le G(n)$과 $\ell\le L(n)$인 모든 쌍에 공통인 무시 가능한 상계 $\eta$를 준다. $1^s$를 입력하고 정확히 $\ell$회 실행한 후 앞의 $\ell$개만 검사한다. [`Simultaneous.mean_abs_gap_le`](OwfCommit/Strings/External/SignalComplete.lean)는 실험 전에 두 공개값을 서로 연관되게 뽑는 임의의 분포에 대해서도 $|\mathbb E g|\le\mathbb E|g|\le\eta(n)$를 보인다. 대화 도중 관찰한 결과에 따라 종료 길이를 정하는 실험이나 길이마다 임의의 다른 프로그램을 주는 경우는 이 양화 범위에 들어가지 않는다. [`exists_generated_capacity`](OwfCommit/Strings/External/SignalBudget.lean)과 `eligible_of_prefix_support`은 도달하는 호출에 필요한 다항 비용과 적용 조건을 다룬다.
