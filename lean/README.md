# 양자 안전 일방향함수에서 커밋먼트와 통계적 영지식 논증까지

[`OwfCommit.V19Theorems.main`](V19Theorems.lean)의 출발점은 **양자 안전 일방향함수가 존재한다는 가정**이다. 이 가정에서 비트 커밋먼트 하나를 구성한다. 이 비트 커밋먼트를 순서대로 실행하면 문자열을 커밋할 수 있고, 같은 비트 커밋먼트로 모든 NP 관계에 대한 통계적 영지식 논증을 얻는다.

| 정리 | Lean에서 확인하는 내용 |
| --- | --- |
| [`main`](V19Theorems.lean) | 한 유한 다항 시간 기계가 모든 입력에서 정확한 함수값을 출력하고, 모형 안의 각 균일 양자 역산기의 성공확률이 무시 가능하다고 가정한다. 이 두 전제에서 아래 비트, 문자열, NP 결론을 모두 얻는다. |
| [`commitment`](V19Theorems.lean) | 원래 [`MainClaim`](MainTheorem.lean)을 만족한다. 고전 메시지만 쓰는 효율적인 비트 커밋먼트가 존재하고 완전한 정확성, 통계적 은닉성, collapse-binding을 동시에 갖는다. |
| [`strings`](V19Theorems.lean) | 공개 길이를 한 다항 시간 프로그램으로 생성할 수 있으면, 각 위치에 독립적인 난수를 쓰는 순차 실행이 효율적이고 완전히 정확하다. 통계적 은닉성과 collapse-binding이 문자열 전체에 대해 성립한다. |
| [`polynomial_strings`](V19Theorems.lean) | 자연수 계수 다항식 $p$가 주어지면 길이 $p(n)$을 생성하는 기계를 직접 얻는다. 이 경우에는 길이에 대한 추가 전제 없이 문자열 정리를 적용한다. |
| [`argument`](V19Theorems.lean) | 모든 유효한 증인에 다항 길이 상계가 있고 한 유한 기계가 모든 입력 쌍에서 다항 시간 안에 정지해 관계를 판정한다고 하자. 정직한 실행에서는 참 문장을 확률 1로 수락하고, 계산적 건전성과 통계적 영지식이 성립한다. 정직한 실행과 시뮬레이터의 다항 시간 상계도 포함한다. |
| [`both`](V19Theorems.lean) | 사용할 함수족을 고정하면 하나의 명시된 프로토콜에 대한 세 성질과 효율성, 모든 NP 관계에 대한 논증을 한꺼번에 얻는다. |
| [`readouts`](V19Theorems.lean) | 검증자가 보관한 메시지를 고전 레지스터로 읽거나 사적 레지스터에 임의의 출력 채널을 적용해도 같은 시뮬레이터와 오차 상계로 참조계까지 함께 비교할 수 있다. |

## 증명을 따라가는 길

1. [일방향함수 가정](PostQuantumOWF.lean)은 다항 출력 길이, 균일한 고전 평가기, 각 허용된 균일 양자 역산기의 무시 가능한 성공확률을 요구한다. 역산기는 보안 매개변수와 균일하게 뽑은 입력의 함수값을 받는다. 같은 함수값을 내는 임의의 원상을 찾으면 성공이다. [원래 평가기](V19UniformInverter.lean)는 시간 초과나 길이 불일치 시 정해진 길이의 영벡터를 반환한다. [정규화](V19PadProofNormalize.lean)는 기계의 실제 출력과 길이를 부호화해 모든 입력에서 정확한 폭을 출력하는 함수족을 만든다. 새 함수값이 같으면 원래 함수값도 같다. [`of_evaluator`와 `existence_iff`](V19Theorems.lean)는 매번 정확한 결과로 정지하는 기계에서 출발할 수 있고 두 존재 가정이 동치임을 보인다. 이때 출력 길이 함수는 바뀔 수 있다.
2. [해시와 실제 평가 코드](V19TargetProofEndpoint.lean), [정직한 실행](V19ConstructProofEndpoint.lean), [측정·복구](V19RepairProofEndpoint.lean), [CHV 하한](V19BoundProofEndpoint.lean)을 연결한다. [기록기의 응답](V19ConstructProofResponses.lean)과 [평균 성공확률을 보존하는 기계](V19CampaignProofEndpoint.lean)를 구성해 [`Responses`와 `Experiments`](V19Complete.lean)를 증명한다.
3. 처음으로 잘못된 교환이 발생하면 그 뒤 어떤 메시지를 붙여도 검증이 실패한다. [중단 시점에 관한 등식](V19FixedExecutionRun.lean)은 즉시 중단하는 실험과 마지막에 거절하는 실험의 수락확률이 비트 측정 여부별로 같음을 보인다. 그래서 [실행 모형](V19FixedExecution.lean)을 함수족 선택보다 먼저 고정할 수 있다.
4. [다항 시간 기계](V19MachineNPBase.lean)와 [균일 검증 회로](V19NPVerifier.lean)로 정의한 NP 관계가 [두 방향 모두 일치한다](V19MachineNPEquivalence.lean). 판정 기계의 [스택과 제어 상태](V19GridNPSim.lean)를 유한 기호로 표현하고, [시간별 계산](V19GridNPRecover.lean)을 [NAND 회로](V19GridNPCompile.lean)로 옮긴다. 반대 방향은 [회로를 계산하는 기계](V19MachineNPReverse.lean)를 만든다.
5. [게이트별 논리식](V19NPFormula.lean)은 NAND 게이트당 세 절을 쓰고 마지막에 출력값을 검사하는 절을 하나 더 둔다. [참인 입력과 만족하는 대입](V19NPWitness.lean)을 연결한다. 만족하는 대입에서 [유향 해밀턴 순환](V19SatPreserve.lean)을 만들고, 순환이 있으면 [만족하는 대입도 존재함](V19SatReflect.lean)을 보인다. [문장과 증인을 그래프와 순환으로 옮기는 두 기계](V19NPReduction.lean)의 정지와 시간도 증명한다. [논증 정리의 결론](V19Main.lean)에서 이 두 기계를 관계별로 얻는다.
6. [유향 순환을 무향 순환으로 바꾼 뒤](DirectedHamiltonian.lean) 순열로 다시 이름 붙인 그래프의 간선 비트를 커밋한다. [건전성 감축](V19ConstructProofDirected.lean)과 [시뮬레이터](V19CoherentProofNormalized.lean)를 [통합 결론](V19TrafficArgument.lean)에 연결한다. 모듈별 보조정리와 개별 가정은 [상세 안내](ProofGuide.ko.md)에 정리했다.

## 문자열 전체를 커밋하는 경우

길이가 $m(n)$인 두 문자열을 비교할 때, 수신자는 앞선 대화와 양자 메모리를 다음 위치에서 계속 쓸 수 있다. 한 비트의 은닉 오차가 $\varepsilon(n)$이면 [전체 기록과 양자 상태의 추적거리](V19StringHiding.lean)는 $m(n)\varepsilon(n)$ 이하이다. 이 결과에는 $m$의 다항 상계만 필요하다.

[결속성 실험](V19StringOpening.lean)에서는 모든 위치의 개봉을 먼저 검증한다. 그런 다음 메시지 문자열만 측정한 경우와 측정하지 않은 경우를 비교한다. 개봉 증인은 측정하지 않는다. [하나의 균일한 송신자와 판별기로 옮기는 증명](V19StringSecurity.lean)은 각 위치에서 생긴 수락확률 차이를 부호를 유지한 채 더한다. 이는 중간 항이 모두 지워져 문자열 전체의 차이가 된다.

이 감축과 [정직한 전체 실행의 비용](V19StringCosts.lean)에는 [공개 길이 생성 조건](V19StringModel.lean)인 `Generated m`을 쓴다. 보안 매개변수에서 길이를 계산하는 유한 프로그램 하나가 모든 $n$에서 다항 시간 안에 동작한다. [상세 증명](ProofGuide.ko.md#문자열-커밋먼트)은 빈 문자열과 패딩을 포함한다.

## 검증 범위

- **계산 모형**은 [역산기](V19UniformInverter.lean), [송신자와 판별기](V19UniformSender.lean), [증명자](V19SharedOpeningProgram.lean), [검증자](V19InputSizedVerifier.lean)에 대해 이 저장소에서 정의한 균일 유한 프로그램과 게이트 의미론을 쓴다. 서로 다른 양자 계산 모형 사이의 일반 동치 정리는 범위 밖이다.
- **효율성**은 [고정된 고전 기계 네 대](V19HonestProofWire.lean)의 호출 입력 길이에 대한 다항 시간과 [정직한 실행](V19HonestProofTiming.lean)의 라운드 수, 난수 길이, 기록 길이에 대한 보안 매개변수의 다항 상계를 포함한다.
- **은닉**에서 수신자는 계산량 제한 없이 임의의 유한 차원 보조 상태와 참조계를 쓸 수 있다. 초기 상태는 송신자가 새로 뽑는 난수와 독립이다. 하나의 무시 가능한 함수가 모든 수신자의 뷰 사이 추적거리를 제한한다.
- **결속**에서는 정직한 수신자와 상호작용한다. 초기 상태 준비·송신·판별을 합친 각 균일 프로그램에 대해, 비트 측정 여부에 따른 두 실험의 무조건부 수락확률 차이의 절댓값이 무시 가능하다. [개봉 검증](CommitmentGames.lean)에서 거절한 경우의 기여는 0이다. 같은 비트의 서로 다른 증인 사이의 중첩은 유지한다.
- **건전성**은 거짓 문장과 증명자 상태를 함께 준비하는 각 균일 프로그램의 평균 수락확률에 관한 보장이다. **영지식**은 검증자마다 증인을 받지 않는 같은 시뮬레이터를 쓴다. [비교 대상](RelationExecution.lean)은 검증자의 최종 보유 상태와 참조계의 결합 상태다. 고정된 각 다항 길이 상계 안의 모든 참 문장과 증인, 초기 결합 상태에 공통인 무시 가능한 오차를 얻는다. [규격 밖의 메모리 입력](V19RejectProofSession.lean)은 명시된 거절 동작을 따른다.
- **고전 메시지의 범위**는 [검증자 메모리에 보존한 정보](V19RetainedFields.lean)다. 양쪽 상태에 이미 고전적으로 저장된 정보를 복사하면 [추적거리가 정확히 보존](V19RetainedOutput.lean)된다. 검증자가 버린 메시지까지 별도로 저장한 전체 대화록은 이 영지식 정리의 출력에 포함하지 않는다. 문자열 은닉성의 비교에는 중단을 포함한 공개 기록 전체가 들어간다.
- **구현 세부 사항**에는 [공개 문맥의 유한 패딩](V19FiniteProofPadding.lean), [초기화된 레지스터 좌표](V19PhysicalSender.lean), [빈 공간과 기록 공간을 교환하는 유니터리](V19TrialDilation.lean), [복구에서 남는 질량을 최대 혼합 상태로 돌리는 채널](V19RestoreProofChannel.lean)이 있다. 패딩은 실제로 도달한 문맥을 포함한다. 이 선택들과 함수의 정규화는 실행을 구체화한 방식이다.
- **결과의 성격**은 프로그램의 존재와 수학적 성질에 대한 Lean 증명이다. `Classical.choice`로 유한 프로그램을 선택하는 부분이 있다. 실제 장치용 코드 추출이나 성능 측정, 원고 문장 전체의 검증, 독립 동료 심사는 포함하지 않는다.

## 재현

Lean 4.34.0과 mathlib v4.34.0의 의존성은 [lean-toolchain](lean-toolchain)과 [lake-manifest.json](lake-manifest.json)에 고정했다. 아래 명령은 `lean` 디렉터리에서 실행한다. 처음 설치할 때는 `lake exe cache get`으로 mathlib 캐시를 받을 수 있다.

```powershell
lake build
lake env lean checks/Claims.lean
lake env lean checks/Scope.lean
lake env lean checks/Axioms.lean
lake env lean checks/Dependencies.lean
lake env lean checks/AdaptivePath.lean
lake env lean checks/AdaptiveOperation.lean
lake env lean checks/NP.lean
lake env lean checks/Strings.lean
```

[NP 예제](checks/NP.lean)는 문장이 증인 끝에 참 비트 하나를 붙인 것과 같은지 판정하는 기계를 만든다. 빈 증인으로 참이 되는 문장에서는 그래프와 순환을 얻는다. 어떤 증인으로도 참이 되지 않는 빈 문장은 순환이 없는 그래프로 옮긴다. 패딩을 풀 때 증인 끝의 거짓 비트를 보존하는지, 절이 하나도 없는 논리식과 빈 절이 하나 있는 논리식을 구별하는지도 검사한다.

[문자열 예제](checks/Strings.lean)는 두 라운드짜리 프로토콜과 실제 송신 프로그램을 정의한다. $m(n)=n$을 대입해 모든 길이에 공통인 프로그램을 구성하고, 빈 문자열과 양의 길이의 모든 인덱스를 검사한다. 이 예제의 목적은 구현 조건을 실제로 충족하는지 확인하는 것이다.

[Claims](checks/Claims.lean)는 전제와 결론을 독립적으로 적은 예제에 공개 정리를 적용한다. [Scope](checks/Scope.lean)는 정리의 타입과 가정을 출력한다. [Axioms](checks/Axioms.lean)는 이름을 지정한 선언들의 공리를 출력한다. [Dependencies](checks/Dependencies.lean)는 모든 최상위 모듈에서 비공개 선언, 구조체와 생성된 선언까지 포함해 의존성을 추적한다. 프로젝트 자체의 공리, 누락된 모듈, 허용 목록 밖의 공리가 있으면 실패한다. 허용 목록은 `propext`, `Classical.choice`, `Quot.sound` 세 개다. 암호학적 가정과 모형의 범위는 정리의 타입에서 확인해야 한다.

Python 3.11 이상에서는 `python checks/verify.py`로 이 절차를 한 번에 실행할 수 있다. 출력에서 선언 이름을 하나씩 대조하며 결과를 `.lake/verification/verified.json`에 기록한다. `python checks/verify.py --replay`는 `lake env leanchecker -v --fresh OwfCommit`도 실행해 외부 의존성을 포함한 논리 선언들을 빈 Lean 커널 환경에서 다시 검사한다. `--no-cache`는 Lake의 빌드 캐시 사용을 끈다. 프로젝트를 처음부터 빌드하려면 기존 빌드 결과가 없는 새 디렉터리를 사용한다.

검사기 자체도 시험할 수 있다. `python checks/test_verify.py`는 불완전한 보고서와 모듈 목록을 탐지하는지 검사한다. `python checks/test_kernel.py`는 격리된 임시 프로젝트를 빌드해 비공개 증명의 공백, 외부 공리에 대한 간접 의존, 모듈 누락 등이 실제로 거부되는지 검사한다.

최종 정리만 사용할 때는 `import V19Theorems`를 쓴다. [`import OwfCommit`](OwfCommit.lean)은 보조 구현과 모형 비교, 예제까지 불러온다.
