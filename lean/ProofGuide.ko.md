# 일방향함수에서 커밋먼트와 통계적 영지식 논증까지

[원고](../paper/owf-commitments.pdf)의 두 주정리는 같은 비트 커밋먼트를 쓴다. 하나는 이 커밋먼트의 정확성, 통계적 은닉성, 붕괴 결합성(collapse-binding)을 증명한다. 다른 하나는 이 커밋먼트로 모든 NP 관계에 대한 통계적 영지식 논증을 구성한다. 문자열 커밋먼트에서는 비트마다, NP 논증에서는 그래프의 간선마다 이 프로토콜을 실행한다.

이 문서는 주정리에서 출발해 각 성질을 보이는 구체적인 증명으로 내려간다. [원고와 Lean의 대응표](../docs/ProofMap.ko.md)는 개별 부등식과 상수, 원고와 형식화에서 증명 경로가 갈리는 곳을 함께 볼 때 유용하다. 프로그램에서 회로로 넘어가는 방향과 반대 방향은 [균일 회로 안내](CircuitGuide.ko.md)에서 설명한다.

## 어디서 시작할까

```lean
import OwfCommit.Theorems
import OwfCommit.CircuitTheorems

#check OwfCommit.Theorems.commitments_and_zk
#check OwfCommit.CircuitTheorems.commitments_and_zk
```

[유한 제어 프로그램에 대한 정리](OwfCommit/Theorems.lean)의 입력은 함수족 $f_n:\{0,1\}^n\to\{0,1\}^{d(n)}$과 두 가지 증명이다. 하나의 고전 다항 시간 기계가 모든 입력에서 정확한 함수값을 내고, 각 균일 양자 다항 시간 역산기의 성공 확률이 무시 가능해야 한다. **일방향함수의 존재는 가정이다.** 이 가정 아래 프로토콜을 먼저 고르고, 그 뒤에 문자열 길이나 NP 관계를 고른다.

[회로 정리](OwfCommit/CircuitTheorems.lean)는 같은 유한 게이트 집합에서 최악 다항 시간에 생성하고 실행하는 균일 회로를 쓴다. 송신자, 거짓 문장 생성기, 증명자, 검증자를 회로로 직접 정의하고, 시뮬레이터도 회로로 구성한다. [`of_machine_one_wayness`](OwfCommit/CircuitTheorems.lean)는 위 두 전제가 주어졌을 때 두 정리가 구성하는 프로토콜의 등식을 준다.

| 확인할 결론 | 읽을 선언 |
| --- | --- |
| 한 함수족에서 얻는 비트 커밋먼트와 모든 NP 논증 | [`Theorems.bit_commitment_and_np_argument`](OwfCommit/Theorems.lean) |
| 단항 길이를 생성하는 기계가 있는 경우의 문자열 커밋먼트 | [`Theorems.string_commitment`와 `polynomial_length_commitment`](OwfCommit/Theorems.lean) |
| 외부에서 정한 길이로 실행할 때의 보안 | [`CircuitConsequences.security_for_public_length`](OwfCommit/Circuits/Consequences.lean) |
| 검증자의 최종 메모리에서 읽는 값과 참조계 | [`Theorems.np_argument_with_readouts`](OwfCommit/Theorems.lean) |
| 대화 중 별도로 쓴 기록과 검증자의 보유 상태를 함께 모의하는 회로 | [`CircuitTheorems.Argument.simulation`](OwfCommit/CircuitTheorems.lean)과 [`Close`](OwfCommit/Circuits/Printing/View.lean) |

### 일방향성 실험에서 보존할 것

[역산 실험](OwfCommit/Model/PostQuantumOWF.lean)은 $x$를 균일하게 고르고 역산기에 $1^n$과 $f_n(x)$를 준다. $f_n(x')=f_n(x)$인 임의의 $n$비트 $x'$를 내면 성공이다. 중단하거나 길이가 다른 답을 내면 실패한다. [`owf_of_total_evaluator`](OwfCommit/Theorems.lean)는 기계의 실행 시간에서 출력 길이의 다항 상계를 얻는다.

[기계 모형의 평가기](OwfCommit/OneWayness/UniformInverter.lean)는 시간 초과나 길이 불일치 때 정해진 폭의 영벡터를 반환하는 경우도 허용한다. [`exists_owf_iff_total_evaluator`](OwfCommit/Theorems.lean)는 이 정의 아래의 존재 가정을 모든 입력에서 정확한 출력으로 정지하는 평가기의 존재 가정으로 바꾼다. [정규화](OwfCommit/OneWayness/Normalization/Normalize.lean)는 실제 출력과 길이를 함께 부호화한다. 새 함수값이 같으면 원래 함수값도 같아 역산 성공을 옮길 수 있다. 이때 함수족과 출력 폭이 바뀔 수 있다. 반면 정확한 평가기를 고정한 [기계와 회로 사이의 동치](OwfCommit/Circuits/OneWayness.lean)는 같은 $f$와 $d$를 유지한다.

### 보안 실험의 양화 순서

[`StatisticallyHiding`과 `CollapseBinding`](OwfCommit/Model/CommitmentGames.lean)의 차이는 오차 함수를 언제 고르는가에 있다.

* **은닉성.** 무시 가능한 함수 하나를 먼저 고른다. 모든 보안 매개변수와 계산량 제한이 없는 모든 수신자에 대해 두 비트에 대한 최종 상태의 추적 거리를 그 함수로 제한한다. 수신자의 초기 상태는 참조계와 얽혀 있어도 되며, 송신자의 새 난수와 독립이다.
* **결합성.** 모든 길이에 쓰는 송신자와 구별 프로그램 하나를 고정한다. 개봉 비트를 측정한 실험과 측정하지 않은 실험의 수락 확률 차이의 절댓값이 무시 가능해야 한다. 이 상계는 프로그램에 따라 달라질 수 있다.

`OpeningTest.challengeState`를 행렬 원소별로 읽어 보면, 행과 열이 모두 유효한 개봉을 나타내는 경우만 남는다. 비트를 측정하면 여기에 두 비트가 같아야 한다는 조건이 더 붙는다. 같은 비트를 여는 서로 다른 증인 사이의 비대각 성분은 남는다. 유효성 검사를 통과한 상태를 다시 정규화하지 않으므로 거절은 수락 확률에 0을 기여한다.

## 두 단계 트리와 정직한 실행

$X$가 균일한 $n$비트 입력이고 $\Pr[f_n(X)=u]=2^{-t}$이면 $u$의 원상은 $2^{n-t}$개다. 첫 단계에서는 $f_n(X)$의 무작위성을, 두 번째 단계에서는 첫 개봉으로 $u$가 드러난 뒤에도 남아 있는 $X$의 무작위성을 쓴다. 아래에서는 트리의 길이 조건이 성립하는 경우를 설명한다. 짧은 입력의 처리는 [공개 일정](OwfCommit/Protocol/HonestImplementation/Grid.lean)에 포함된다.

1. [잎의 계산](OwfCommit/Extraction/NativeIHSource.lean)에서 송신자는 시드와 해시 출력을 이어 붙여 라벨을 만든다. [대화형 해싱](OwfCommit/Hashing/InteractiveHashing.lean)에서 수신자가 삼각 행렬의 행을 보내고 송신자는 라벨과의 내적을 답한다. 자유 좌표에 해당하는 비공개 인덱스와 공개 기록이 있으면 역대입으로 원래 라벨을 복원할 수 있다.
2. [부모 노드](OwfCommit/Trees/NativeHonestTree.lean)는 자식들의 비공개 인덱스를 이어 붙인 문자열에 같은 절차를 적용한다. [실행 순서](OwfCommit/Binding/NativeTape.lean)가 중요하다. 첫 단계에서는 모든 잎을 마친 뒤 부모 도전을 받는다. 두 번째 단계에서는 한 부분 트리를 끝낸 뒤 다음 부분 트리를 시작한다.
3. 각 단계에서 해시로 몇 비트를 남길지 정하는 임계값들을 [공개 격자](OwfCommit/Trees/ProtocolGrid.lean)에 나열한다. 송신자는 [공유 비트들의 XOR](OwfCommit/Opening/HonestOpening.lean)이 원래 비트가 되도록 정하고, 임계값 조합마다 공유 비트 하나를 배정한다. [반복 프로토콜](OwfCommit/Commitment/SharedCommitment.lean)은 한 조합에 속한 여러 복사본이 같은 비트로 열리는지 검사한다.

### 한 복사본의 두 분기

[비트 프로토콜](../paper/sections/bit_protocol.tex)과 [메시지 정의](OwfCommit/Commitment/TwoPhaseCommitment.lean)를 함께 보면, 첫 단계가 끝나고 분기를 선택할 때까지의 네 메시지는 다음과 같다. 공유 비트를 $b$, 첫 루트의 인덱스를 $d^{(1)}$, 새로 고른 균일 문자열을 $\sigma$라 하자.

| 차례 | 보내는 쪽 | 메시지 |
| --- | --- | --- |
| 1 | 송신자 | $p_1=d^{(1)}\oplus\sigma$ |
| 2 | 수신자 | 해시 키 $K$ |
| 3 | 송신자 | $y=H_K(\sigma)$ |
| 4 | 수신자 | 공정한 동전으로 고른 분기 |

첫 분기에서는 새 한 비트 해시 $h$와 $p=b\oplus h(\sigma)$를 보낸다. 둘째 분기에서는 $\sigma$를 포함한 첫 단계를 열고 해시값까지 검사한 뒤, 두 번째 단계의 루트 인덱스로 $b$를 가린다. [개봉 검증](OwfCommit/Opening/HonestOpening.lean)은 각 노드의 식과 두 단계 사이의 원상 관계를 확인한다. [공유 비트 판독](OwfCommit/Opening/DecodedShares.lean)은 전체 개봉이 수락되면 각 복사본에서 읽은 비트가 해당 공유 비트와 같음을 보인다.

### 공개 중단과 메시지 형식

원고에서 한 행의 도전과 답은 한 쌍이다. 송신자가 먼저 쓰는 [Lean의 교환 순서](OwfCommit/Trees/NativeHonestTree.lean)는 이를 빈 송신과 도전, 한 비트 답과 빈 확인 응답으로 나눈다. [통신 일정](OwfCommit/Protocol/Traffic/TrafficCalendar.lean)은 공개 규칙이 값을 결정하는 필드를 생략한다. 값이 규칙과 다르면 그 값을 보존한다. 공개 메시지가 없는 시점에도 다음 비공개 측정과 중단이 가능하다.

[개봉 점수](OwfCommit/Protocol/Traffic/CompactOpening.lean)는 비트를 측정하는 경우와 측정하지 않는 경우에 각각 같다. [수신자와 참조계의 상태](OwfCommit/Protocol/Traffic/CompactReceiver.lean)도 공개 기록의 인덱스를 바꾸어 쓰면 같다. 잘못된 교환이 하나라도 있으면 이후 어떤 메시지를 붙여도 개봉은 실패한다. [중단 시점의 등식](OwfCommit/Model/FixedExecutionRun.lean)으로 즉시 중단하는 실험과 끝에서 거절하는 실험을 비교한다. 이로써 [실행 모형](OwfCommit/Model/FixedExecution.lean)을 함수족 선택에 앞서 고정할 수 있다.

### 정직한 실행의 시간과 통신량

정직한 송신, 응답, 개봉, 검증을 담당하는 네 기계는 각각 호출 입력의 길이에 대해 다항 시간에 동작한다. [전체 실행의 시간 증명](OwfCommit/Protocol/HonestImplementation/Timing.lean)은 라운드 수, 난수 길이, 실제 기록의 길이를 보안 매개변수의 다항식으로 제한한다. 개봉과 기록을 처리할 때는 다음 계산이 필요하다.

[일정 공식](OwfCommit/Protocol/HonestImplementation/Grid.lean)은 트리를 쓰는 길이와 짧은 입력의 예외 처리를 모두 포함한다. [층별 합](OwfCommit/Protocol/HonestImplementation/Levels.lean)은 각 층의 노드 수와 한 노드의 비용을 곱해 더한다. [두 단계의 시드 길이 합](OwfCommit/Protocol/HonestImplementation/Seeds.lean)은 내부 노드와 루트에서 임계값에 무관하다. 잎에서 임계값으로 `2 * depth n + 4`를 선택하면 가장 긴 송신 테이프를 얻는다. [수신자 비트 수와 라운드 수](OwfCommit/Protocol/HonestImplementation/Calendar.lean)는 실제 삼각 행렬과 노드별 교환 횟수로 센다.

[대화 기록](OwfCommit/Machines/WordAlgorithms/History.lean)은 길이가 서로 다른 송신과 응답을 각각 프레임에 담는다. [행 판독](OwfCommit/Protocol/HonestImplementation/Row.lean)은 피벗 앞의 0, 피벗의 1, 나머지 길이를 검사한다. [역대입](OwfCommit/Protocol/HonestImplementation/Lookup.lean)은 마지막 행부터 한 행씩 처리하며, 빈 문자열과 거절을 구별하는 비트를 달고 계산한 뒤 원래 프로토콜의 출력 형식으로 돌려놓는다. [기초 연산](OwfCommit/Protocol/HonestImplementation/Primitives.lean)는 일방향함수 계산과 출력 길이 코드, 공개 키 해시의 계산 코드에서 출발해 다섯 함수의 값을 임의의 입력에 대해 계산한다.

[두 입력을 함께 읽는 순회](OwfCommit/Protocol/HonestImplementation/Cursor.lean)는 첫 개봉이 정하는 트리 모양으로 두 번째 개봉을 읽는다. [복원 정리](OwfCommit/Protocol/HonestImplementation/Forest.lean)는 노드 하나에 반복 한 번이면 충분하다는 것을 보인다. 같은 프로그램은 첫 개봉만 주어진 경우에 두 번째 입력을 0으로 채워 사용한다. [저장량 계산](OwfCommit/Protocol/HonestImplementation/Account.lean)에서 부모를 만든 뒤 남는 데이터는 자식들의 데이터 합과 부모 자체의 크기 이내다. [판독 결과](OwfCommit/Protocol/HonestImplementation/Read.lean)는 원래의 두 디코더와 같은 입력을 수용하며 잘못된 입력에도 [실행 상계](OwfCommit/Protocol/HonestImplementation/Parse.lean)가 적용된다.

[실행 시간 판정](OwfCommit/Machines/WordAlgorithms/Total.lean)에서는 정상적으로 빈 문자열을 출력한 경우와 시간 초과를 구별한다. [입력 배치](OwfCommit/Circuits/Arithmetic/Init.lean), [기계 한 단계](OwfCommit/Circuits/Arithmetic/Tick.lean), [결과 읽기](OwfCommit/Circuits/Arithmetic/Read.lean)를 합치면 가역 평가 회로를 얻는다. [행렬 원소의 등식](OwfCommit/Circuits/Arithmetic/Xor.lean)에 따르면 입력과 참조계는 유지되고 출력에만 계산 결과를 XOR한다. [해시 회로](OwfCommit/Hashing/IndexedCircuit/Endpoint.lean)의 구현에 쓰이는 성질이다.

## 은닉성에는 임계값 조합 하나로 충분하다

어느 이미지에서 두 단계에 얼마씩 무작위성이 남는지는 함수에 따라 달라진다. [잎에서의 임계값 선택](OwfCommit/Extraction/SourceBucket.lean)은 첫 단계에 유리한 입력과 둘째 단계에 유리한 입력이 전체를 덮고 적어도 $1/n$의 비율로 겹치게 한다. [일곱 자식의 이항분포](OwfCommit/Commitment/OverlapBound.lean)와 [깊이에 대한 귀납](OwfCommit/Commitment/OverlapInduction.lean)을 사용해 겹침의 하한을 $1/14$에 이를 때까지 층마다 두 배로 늘린다.

이 선택은 분석에서만 필요하다. [대화형 해싱의 은닉 보조정리](OwfCommit/Hashing/IHHiding.lean)는 앞선 답에 따라 도전을 고르는 수신자도 다룬다. $m$비트를 공개한 뒤 조건부 충돌 확률의 제곱근을 평균한 값은 공개 전의 최대 $2^{m/2}$배다. 노드마다 이 상계와 해시 길이를 조합한다.

| 단계 | 핵심 등식 또는 부등식 |
| --- | --- |
| [잎](OwfCommit/Trees/SourceProtocol.lean)과 [부모](OwfCommit/Trees/SubtreeStep.lean) | 첫 단계는 선택한 입력 집합에서, 둘째 단계는 공개된 이미지의 원상 위 균일분포에서 출발한다. 부모의 임계값을 만족하는 자식들의 소속 패턴을 원래 확률에 따라 더한다. |
| [첫 단계](OwfCommit/Commitment/RecursiveHiding.lean)와 [난수 테이프](OwfCommit/Trees/RecursiveTape.lean) | 각 자식의 난수 분포를 송신자의 실제 테이프에서 얻고, 트리 전체에 귀납을 적용한다. [실제 루트 출력](OwfCommit/Binding/SelectedRootRead.lean)이 이 계산에서 얻은 출력과 같다. |
| [첫 개봉 정보의 복원](OwfCommit/Protocol/Traffic/ParsedOpening.lean)과 [둘째 단계](OwfCommit/Opening/OpenedRecursion.lean) | 첫 개봉에서 함수값과 노드별 실행 이력을 얻는다. 양의 확률로 도달한 개봉을 고정하면 각 입력은 그 원상 집합에서 균일하고 둘째 단계의 난수는 독립이다. |
| [도달 확률](OwfCommit/Binding/SecondPhase/SecondIdentification.lean) | 조건부로 계산한 완료 확률에 그 첫 개봉의 원래 확률을 곱하면 실제 실행의 질량을 얻는다. 나쁜 기록의 총질량은 [이항분포의 꼬리 확률](OwfCommit/Binding/CheckpointMass.lean)로 제한한다. |

첫 분기에서는 $\sigma$의 압축된 해시가 드러나도 $h(\sigma)$가 거의 균일해야 한다. [원고](../paper/sections/tcr.tex)는 남은 해시 보조정리(leftover hash lemma)를 쓴다. [Lean의 증명](OwfCommit/Commitment/MaskHiding.lean)은 고정된 압축값의 원상마다 부호합의 이차 모멘트를 계산한다. 입력보다 출력이 $g$비트 짧을 때 두 비트를 가린 분포의 통계적 거리는 $2^{-g/2}$ 이하이다. [한 비트 해시](OwfCommit/Commitment/ToeplitzMask.lean)는 서로 다른 입력의 충돌 확률이 정확히 $1/2$이다.

좋은 임계값 조합에서만 공유 비트를 뒤집으면 전체 XOR가 뒤집힌다. [공유 비트의 반복](OwfCommit/Commitment/SharedHiding.lean)은 그 조합의 복사본을 하나씩 바꾸어 은닉 오차를 더한다. [수신자의 양자 상태](OwfCommit/Commitment/ReceiverSimulation.lean)는 공개된 고전 이력이 같을 때 참조계를 포함한 조건부 상태가 같다는 사실로 비교한다. 따라서 [최종 은닉성](OwfCommit/Commitment/PublicHiding.lean)에서 하나의 오차 상계가 중단을 허용하는 모든 수신자에게 적용된다.

## 결합성은 모든 임계값 조합에서 보여야 한다

### 전체 비트에서 한 공유 비트로

유효성 검사를 마친 상태를 $\rho_0$, 처음 $j$개의 공유 비트에 위상 반전을 적용한 상태를 $\rho_j$라 하자. $\mathcal E_j$는 $j$번째 공유 비트를 측정하고 결과를 버리는 연산, $\mathcal E_{\mathrm{par}}$는 XOR에 대한 같은 연산이다. 공유 비트가 $G$개일 때 [행렬 항등식](OwfCommit/Commitment/XorHybrid.lean)은 다음과 같다.

$$
\rho_0-\mathcal E_{\mathrm{par}}(\rho_0)
=\sum_{j=1}^G \bigl(\rho_{j-1}-\mathcal E_j(\rho_{j-1})\bigr)
=\frac12\sum_{j=1}^G(\rho_{j-1}-\rho_j).
$$

[공유 비트 측정](OwfCommit/Opening/ShareMeasurement.lean)은 이 식을 실제 개봉에 적용한다. 최종 수락 효과를 취하면 부호 있는 격차들이 더해진다. [패딩한 범위](OwfCommit/Binding/Ordered/OrderedPublic.lean)에서 위치를 뽑으면 전체 격차를 범위의 크기로 나눈 평균을 얻는다. 범위 밖에 덧붙인 자리는 격차가 0이다.

### 표적은 키를 받기 전에 정한다

[표적 충돌 실험](OwfCommit/Binding/Reduction/UniformCollisionBackend.lean)에서는 표적을 선택한 뒤 키를 받고, 그때까지 보유한 사적 상태를 사용해 같은 해시값을 내는 다른 입력을 찾아야 한다. 문제는 개봉을 구별하는 최종 검사가 키를 받은 뒤 한참 지나서야 가능하다는 점이다.

[반사 부등식](OwfCommit/Quantum/ReflectionBound.lean)이 최종 검사와 개봉을 연결한다. 구별 격차를 $d$, 판정 검사를 더 큰 공간에 구현한 사영을 $E$라 하자. 비트를 측정하고 $I-2E$를 적용한 뒤 반대 비트의 유효한 개봉을 얻을 확률은 거절을 실패로 세어도 $4d^2$ 이상이다. [실제 판독](OwfCommit/Circuits/Realization/PhysicalReadout.lean)에서는 유효성 검사를 통과한 질량도 따로 유지한다.

[환원](../paper/sections/compiler.tex)은 첫 마스크 $p_1$을 보낸 뒤 실제 키 $K$를 받기 전에 비공개 시행으로 목록을 만든다. 시행마다 새 키를 뽑고 둘째 분기를 강제한 다음, 반사 전후에 반대 비트로 열리는 경우에만 문자열을 기록한다. 길이 $W$까지 늘린 목록에서 한 자리를 뽑아 표적으로 정한다. [키의 독립성](OwfCommit/Binding/PreKeyExecution.lean)은 그때까지의 공개 기록과 사적 상태를 함께 고정해도 성립한다.

* **목록에 $H_K(a)=y$인 항목이 있다.** 맞는 항목을 미리 뽑았을 확률은 적어도 $1/W$다. 첫 분기에서는 그 항목이 비트 $p\oplus h(a)$를 정한다. 반사 전후 개봉 중 하나는 이 비트와 다르므로 [표적 충돌](OwfCommit/Opening/OpeningReadout.lean)을 준다.
* **목록에 그런 항목이 없다.** 둘째 분기에서 첫 개봉을 통과한 $\sigma$는 목록 밖에 있다. 따라서 [정지한 시행의 분석](OwfCommit/Recording/Coverage/RecordedCopy.lean)은 이 사건과 반대 비트로의 전이가 동시에 성공할 확률을 제한한다.

### 실제 목록과 분석용 후보 집합

두 집합은 서로 다른 시점에 만들어진다. 모든 잎의 첫 단계가 끝나고 부모 도전이 시작되기 전에 [잎의 기록](../paper/sections/source_recording.tex)을 만든다. 분석은 이 기록과 이후의 공개 트리로 후보 집합을 정의한다. 실제 환원은 후보 집합을 열거하지 않는다. 실제 목록은 루트에서 마스크가 나온 뒤 기록한 최대 $W-1$개의 문자열이다.

1. **잎의 부분 측정.** 개봉을 준비한 뒤 무작위 잎과 새 해시 $g$를 고른다. 인덱스 $z$와 짧은 지문 $g(f_n(x))$만 측정한다. 같은 인덱스와 지문을 갖는 증인들은 중첩을 유지할 수 있다. 이미지의 확률이 정한 임계값 이상이면 이를 무거운 이미지라고 부른다. 분석은 라벨과 지문에 모두 맞는 무거운 이미지가 존재하는 [최초의 기록](OwfCommit/Recording/Coverage/LoggedCandidates.lean)을 잎마다 고른다.
2. **부모의 후보 수.** 자식 후보를 먼저 고정하고 [부모 도전의 기댓값](OwfCommit/Trees/SubtreeTupleLaw.lean)을 계산한다. [루트 후보 수](OwfCommit/Recording/Coverage/RecordedRootMean.lean)의 기댓값은 $25$ 이하이고 [원고](../paper/sections/parent_recording.tex)는 $32$를 쓴다. 이 상계가 개별 실행의 후보 수에 그대로 적용되지는 않는다.
3. **목록에서 빠질 확률.** [균일한 정지 시점](OwfCommit/Recording/RecordingCoverage.lean)에서 후보가 처음 나타날 확률을 제한한다. 후보 밖에서 시행이 성공하려면 무거운 잎의 인덱스를 놓쳤거나 [둘째 단계의 예외](OwfCommit/Binding/Reduction/RecordedBindingBound.lean)가 발생해야 한다. [둘째 루트의 계산](OwfCommit/Binding/SecondPhase/SecondRootCount.lean)은 새 도전에서 가능한 출력을 모두 덮어 예외 확률을 제한한다.
4. **최종 검사에 주는 영향.** [추정과 복구](OwfCommit/Recording/RepairBounds/Endpoint.lean)는 각 측정 후 추측 성공 확률의 손실을 제한한다. [결과를 묶는 부등식](OwfCommit/Recording/GroupedRepair.lean)으로 그 손실에도 후보 수의 기댓값을 쓴다. 복구 과정에서 이후 개봉 분포가 달라질 수 있다. 그래서 잎의 준비 단계에서 부모 상호작용과 무작위 횟수의 루트 시행, 복구까지 모의한다. [`outside_eq`](OwfCommit/Recording/Roots/LookaheadWitness.lean)는 이 모의 실행을 실제 누락 확률 계산과 연결한다.

### 잎에서 두 인덱스가 자주 나오면 왜 역산할 수 있는가

[잎별 계산](OwfCommit/Recording/SourceRecordCounting.lean)은 처음 기록할 때의 누락과, 같은 잎에서 이미 기록한 값과 다른 적격 인덱스가 나오는 경우를 나눈다. 첫 적격 기록은 잎마다 한 번뿐이다. 두 번째 경우에 대화형 해싱 추출기를 쓴다.

[원고의 부분 측정 정리](../paper/sections/source.tex)는 일반적인 실험을 대상으로 한다. Lean은 이 증명에서 필요한 [인덱스와 라벨의 폭](OwfCommit/Extraction/CHV/PaperEndpoint.lean)을 확인하고, 그 조건에서 [Chevalier–Holin–Vu 추출 하한](OwfCommit/Extraction/SuccessBound/Endpoint.lean)을 증명한다. 다음 순서로 정직한 실험과 추출 실험이 같은 대상을 검사하는지 확인할 수 있다.

| 확인할 점 | 증명 |
| --- | --- |
| 초기 상태 | [선택한 잎의 실행](OwfCommit/Extraction/CHV/SourceInput.lean)에서 선택한 공개 복사본의 대화와 조건부 양자 상태, 중단 질량을 구한다. 이 상태는 역산 도전과 독립이다. |
| 마지막 측정 | [공통 실험](OwfCommit/Extraction/CHV/CommonGame.lean)은 같은 송신자, 준비 상태, 공동 개봉 측정을 쓴다. 첫 라벨이 표적이면 증인을 읽고, 아니면 복구와 두 번째 개봉을 계속한다. [반환 확률](OwfCommit/Extraction/CHV/ReturnedOracle.lean)의 비교는 되감기 직후의 임의 상태에 성립한다. |
| 사적 경로 | [보조 공간](OwfCommit/Extraction/CHV/RetainAncilla.lean)은 같은 라운드의 기록과 되감기를 끝낸 뒤 버린다. [접두부별 비교](OwfCommit/Extraction/CHV/AdaptiveComparison.lean)는 같은 공개 응답을 낸 모든 사적 경로의 수락 질량을 더한다. 중단된 경로의 기여는 0이다. |
| 실제 역산 도전 | $Y=f_n(X)$가 주어지면 무작위 $h$에 대해 $(h,h(Y))$를 표적으로 사용한다. [지문 충돌 상계](OwfCommit/Extraction/FingerprintBound.lean)로 가벼운 이미지도 지문 검사를 통과하는 오차를 빼고 [역산 성공 하한](OwfCommit/Extraction/CHV/MeasuredTransfer.lean)을 얻는다. |

원고는 공개 위치들의 혼합에 추출 하한을 한 번 적용한다. Lean은 먼저 [개별 위치의 하한](OwfCommit/Extraction/CHV/NativeInversion.lean)을 얻는다. 패딩을 포함한 평균 점수가 $2\varepsilon$ 이상이면 점수가 $\varepsilon$보다 큰 위치를 고를 확률은 적어도 $\varepsilon$이다. [위치별 하한의 평균](OwfCommit/Extraction/CHV/FixedCHVPooled.lean)에는 이 선택 확률이 한 번 더 곱해진다. [매개변수 선택](OwfCommit/Extraction/CHV/FixedCHVBudget.lean)은 그 손실까지 반영해도 필요한 역다항 하한이 남음을 보인다.

### 중간 정리의 전제가 사라지는 곳

[표적 해시](../paper/sections/tcr.tex)는 같은 일방향함수로 구성한다. [길이 보존 단계](OwfCommit/Hashing/LengthPreserving/Field.lean)에서는 균일한 입력의 접두부를 사용하고 출력을 0으로 채운다. [역산 환원](OwfCommit/Hashing/LengthPreserving/Game.lean)은 패딩한 함수의 역산 성공 확률이 원래 함수의 역산 성공 확률 이하임을 보인다. [한 비트 압축](OwfCommit/Hashing/TargetReduction/Core.lean)과 [반복 압축](OwfCommit/Hashing/TargetReduction/Packet.lean)을 거쳐 [공통 XOR 이동](OwfCommit/Hashing/ShiftedTargetHash.lean)을 적용한다. 충돌이 생기면 적어도 한 블록이 달라지므로, 미리 고른 블록에서 그 충돌을 읽을 확률로 환원 손실을 계산할 수 있다.

[조건부 결합성 증명](OwfCommit/Protocol/Construction/Endpoint.lean)에는 해시 키에 대한 응답과 평균 실험을 구현하는 조건이 있다. [응답 기계](OwfCommit/Protocol/Construction/Responses.lean)와 [평균 실험의 기계](OwfCommit/Recording/Construction/Endpoint.lean)를 만들어 [`ProtocolSecurity.collapse_binding`](OwfCommit/Protocol/ProtocolSecurity.lean)에 대입한다. 즉 주정리에 쓰인 절차의 구현은 증명 안에서 구성되므로 별도의 해시 가정이나 변환 가정이 필요 없다.

마지막 오차 계산에서 [원고](../paper/sections/assembly.tex)는 무한히 많은 길이에서 한 부호의 격차가 역다항 이상이라고 가정한 뒤 모순을 얻는다. [Lean의 계산](OwfCommit/Binding/NativePreparedCommitment.lean)은 지수 $k$를 먼저 고르고 [반복 횟수](OwfCommit/Binding/Reduction/PublicModelSchedule.lean)를 정한다. 충분히 큰 모든 $n$에서 두 부호 각각의 격차가 $(n+1)^{-k}$ 이하임을 보인다. 개별 길이의 상수와 반복 횟수에는 차이가 있다. 두 증명 모두 격차의 절댓값이 무시 가능하다는 결론을 준다.

## 문자열 커밋먼트

[`Theorems.string_commitment`](OwfCommit/Theorems.lean)는 [원고의 문자열 따름정리](../paper/sections/assembly.tex)에서 길이를 직접 계산하는 경우에 대응한다. 보안 매개변수 $n$에서 공개 길이 $m(n)$의 비트를 차례로 커밋한다. 각 위치에서 정직한 쪽은 난수 테이프를 새로 뽑는다. 상대방은 이전 대화와 사적 양자 메모리를 유지할 수 있다.

### 공개 길이를 생성할 때

1. [공개 길이 조건](OwfCommit/Strings/Model.lean)인 `Generated m`은 입력 $1^n0$에서 $1^{m(n)}$을 계산하는 다항 시간 프로그램 하나의 존재를 뜻한다. 이로부터 [다항 길이 상계](OwfCommit/Strings/Decay.lean)가 따른다. [`efficient`](OwfCommit/Strings/Costs.lean)는 각 위치에서 송신, 응답, 개봉, 검증 기계를 호출하는 데 드는 시간, 라운드 수, 양측 난수와 부호화한 기록 길이를 합산한다.
2. [정확성 정리](OwfCommit/Strings/Opening.lean)는 모든 위치의 개봉이 모든 정직한 난수 선택에서 함께 수락됨을 증명한다. 빈 문자열에서는 검사할 위치가 없다.
3. [은닉성 정리](OwfCommit/Strings/Hiding.lean)는 앞선 기록에 따라 다음 양자 연산을 고르는 수신자도 다룬다. 수신자의 메모리와 참조계의 조건부 상태는 같은 기록에서 일치한다. 따라서 중단 기록까지 포함한 두 최종 상태의 추적 거리를 기록에 대한 한 검사의 편향으로 표현한다. 한 위치씩 바꾸면 이 거리는 $m(n)\varepsilon(n)$ 이하이다. 여기서 $\varepsilon(n)$은 단일 비트의 은닉 오차다. 은닉성만 보일 때는 $m$의 다항 상계면 충분하다.
4. [`Test.challengeState`](OwfCommit/Strings/Opening.lean)는 먼저 전체 개봉을 검증하고, 수락한 부분에서 메시지 문자열만 측정할지 결정한다. 문자열이 같은 두 항 사이의 중첩은 개봉 증인이 달라도 보존한다. 거절은 수락 확률에 0을 더하므로 수락 조건으로 다시 정규화하지 않는다.
5. [`Uniform`](OwfCommit/Strings/Model.lean)은 고전 제어와 양자 메모리를 지닌 송신자에 대해 유한 명령의 생성과 크기만 제한한다. [`compile_sampled_sender`](OwfCommit/Strings/Compile.lean)가 모든 $n$에서 공통으로 쓸 유한 프로그램 쌍 $B$를 만든다. 선택한 위치에서 실제 수신자를 쓰고 나머지 위치의 상호작용은 내부에서 실행한다. [`realized_gap`](OwfCommit/Strings/Total.lean)이 이 실행의 수락 확률을 계산한다.

자연수 계수 다항식으로 길이를 정하면 [`polynomial_length`](OwfCommit/Strings/Security.lean)가 길이를 생성하는 기계를 제공한다. 단항식 $a n^k$에는 [거듭제곱과 곱셈](OwfCommit/Machines/WordAlgorithms/Mul.lean)을 쓰고, 다항식의 합에는 [덧셈](OwfCommit/Machines/WordAlgorithms/Join.lean)을 쓴다. 따라서 $n^2+3n+1$ 같은 길이에는 [`polynomial_length_commitment`](OwfCommit/Theorems.lean)를 바로 적용할 수 있다.

위치를 균일한 비트로 뽑기 위해 $p(n)=2^{\lceil\log_2(m(n)+1)\rceil}$개까지 자리를 늘린다. 실제 위치에서는 앞선 비트들만 측정한 경우와 현재 비트까지 측정한 경우의 차이를 쓴다. [부호를 유지해 합하면](OwfCommit/Strings/Average.lean) 중간 항이 지워지고 패딩 자리는 0을 기여한다. [`exists_bit_sender_with_scaled_gap`](OwfCommit/Strings/Security.lean)의 등식은 다음과 같다.

$$
\Delta_{\mathrm{bit}}(B,n)
=\frac{\Delta_{\mathrm{str}}(A,n)}{p(n)},\qquad
m(n)+1\le p(n)\le 2(m(n)+1).
$$

길이가 3이면 네 자리에서 뽑는다. 처음 세 자리는 각각 첫째, 둘째, 셋째 비트를 추가로 측정할 때의 차이를 준다. 넷째 자리는 차이가 0이다. 길이가 0이면 한 자리뿐이고 그 자리의 차이가 0이다. 평균을 낸 뒤 절댓값을 취한다. [`restore`](OwfCommit/Strings/Decay.lean)는 다항식으로 제한된 $p(n)$을 다시 곱해도 무시 가능성이 유지됨을 보인다. 이 결론은 순차 실행과 전체 문자열의 개봉을 대상으로 한다.

### 공개 길이를 외부 입력으로 받을 때

다항식으로 상계된다는 조건은 길이열 자체를 다항 시간에 계산할 수 있다는 조건보다 약하다. [`separation`](OwfCommit/Circuits/Honest/PublicLength.lean)은 $2n+1\le m(n)\le 2n+2$를 만족하면서 `Generated m`이 성립하지 않는 예다. [외부 길이 정리](OwfCommit/Circuits/Consequences.lean)에서 정직한 쪽은 주어진 길이에 맞추어 실행한다. [공통 실행 회로](OwfCommit/Circuits/Security/QPTReplay.lean)의 입력에는 길이와 정직한 난수가 들어간다.

길이마다 격차의 부호가 달라지면 길이를 무작위로 골라 합하는 과정에서 항들이 상쇄될 수 있다. [제곱 격차 상계](OwfCommit/Strings/External/Positive.lean)는 각 위치에서 수락 효과를 기준으로 상태를 반사한 뒤 0에서 1로 전이하는 질량을 사용한다. [반사 회로](OwfCommit/Strings/External/Reflect.lean)는 수락 비트 계산, T 게이트 네 번, 역계산을 수행한다. [개봉 실험](OwfCommit/Strings/External/ArmGap.lean)의 실제 점수 차이가 이 비음수량과 같다. 따라서 길이와 위치를 평균할 때 부호의 상쇄가 없다. 생성 가능한 상한을 $U$로 잡고 $M=2^{\lceil\log_2(U+1)\rceil}$이라 두면 [길이와 위치를 추출하는 환원](OwfCommit/Strings/External/Universal.lean)은 길이별 격차 제곱에 $2UM^2$ 손실을 준다. $M$은 $2(U+1)$ 이하이므로 이 손실은 다항식으로 상계된다.

[길이를 첫 호출의 고전 입력에 넣는 게임](OwfCommit/Strings/External/SignalGame.lean)에서는 초기에 공개 입력도 추출한다. [세 번 추출하는 환원](OwfCommit/Strings/External/SignalBinding.lean)의 손실은 $2UM^3$이다. 충분한 제어 용량을 [예약](OwfCommit/Strings/External/SignalWiden.lean)하면 실제 입력은 잘리지 않고 대화와 상태의 분포는 보존된다. [회로 정리](OwfCommit/Strings/External/SignalComplete.lean)는 한 균일 송신자에 대해 처음 받은 단항 신호와 실제 실행 길이의 모든 허용된 조합에 공통 상계를 준다. 두 값은 서로 달라도 되고 상관관계가 있어도 된다. 둘 다 대화가 시작되기 전에 정한다. [회로 안내](CircuitGuide.ko.md)에서 이 두 환원의 양화 범위와 손실을 비교한다.

## 비트 커밋먼트에서 통계적 영지식으로

[`Theorems.np_argument`](OwfCommit/Theorems.lean)의 입력은 다항식으로 상계된 증인 길이와 입력 쌍의 관계를 다항 시간에 판정하는 기계다. 증인을 보존하는 해밀턴 순환 환원기, 정직한 두 참여자와 검증자별 시뮬레이터는 [결론](OwfCommit/Protocol/Traffic/TrafficArgument.lean)에서 얻는다.

### 문장과 증인을 그래프와 순환으로 옮기기

1. [다항 시간 기계](OwfCommit/Arguments/Reduction/MachineNPBase.lean)와 [균일 검증 회로](OwfCommit/Arguments/Reduction/NPVerifier.lean)로 정의한 NP 관계가 [두 방향 모두 일치한다](OwfCommit/Arguments/Reduction/MachineNPEquivalence.lean). 판정 기계의 [스택과 제어 상태](OwfCommit/Arguments/Reduction/GridNPSim.lean)를 유한 기호로 표현하고, [시간별 계산](OwfCommit/Arguments/Reduction/GridNPRecover.lean)을 [NAND 회로](OwfCommit/Arguments/Reduction/GridNPCompile.lean)로 옮긴다. 반대 방향은 [회로를 계산하는 기계](OwfCommit/Arguments/Reduction/MachineNPReverse.lean)를 만든다.
2. [게이트별 논리식](OwfCommit/Arguments/Reduction/NPFormula.lean)은 NAND 게이트당 세 절을 쓰고 마지막에 출력값을 검사하는 절을 하나 더 둔다. [참인 입력과 만족하는 대입](OwfCommit/Arguments/Reduction/NPWitness.lean)을 연결한다. 만족하는 대입에서 [유향 해밀턴 순환](OwfCommit/Arguments/SAT/Preserve.lean)을 만들고, 순환이 있으면 [만족하는 대입도 존재함](OwfCommit/Arguments/SAT/Reflect.lean)을 보인다. [문장과 증인을 그래프와 순환으로 옮기는 두 기계](OwfCommit/Arguments/Reduction/NPReduction.lean)의 정지와 시간도 증명한다. [논증 정리의 결론](OwfCommit/Protocol/NPArguments.lean)에서 이 두 기계를 관계별로 얻는다.
3. [유향 순환을 무향 순환으로 바꾼 뒤](OwfCommit/Arguments/Graph/DirectedHamiltonian.lean) 순열로 다시 이름 붙인 그래프의 간선 비트를 커밋한다. [건전성 환원](OwfCommit/Protocol/Construction/Directed.lean)과 [시뮬레이터](OwfCommit/Simulation/Coherent/Normalized.lean)를 [통합 결론](OwfCommit/Protocol/Traffic/TrafficArgument.lean)에 연결한다.

[그래프 논증](OwfCommit/Arguments/Graph/HamiltonianProtocol.lean)의 증명자는 꼭짓점을 순열로 다시 배치한 그래프에 대해 서로 다른 꼭짓점 쌍마다 인접 여부를 커밋한다. 도전 0에서는 전체 인접 행렬과 순열을, 도전 1에서는 순환의 간선들만 연다. 꼭짓점 수를 $h$라 하면 각각 $\binom{h}{2}$개와 $h$개의 개봉을 검사한다. [비트열 검증](OwfCommit/Arguments/Graph/GraphWire.lean)은 잘못된 순열이나 여분의 비트도 거절한다. 올바른 증인은 어느 도전이 오더라도 [모든 정직한 반복](OwfCommit/Protocol/MeasuredArgument.lean)에서 수락된다.

### 건전성에서 무엇을 평균하는가

[거짓 문장 조건](OwfCommit/Circuits/Printing/Origin.lean)은 **양의 확률로 나오는 모든 문장에 증인이 없다**는 것이다. [생성기의 측정](OwfCommit/Arguments/Provers/Generator.lean)으로 문장과 증명자의 보유 상태가 함께 정해진다. 이 둘은 상관관계가 있을 수 있다. 건전성의 상계는 같은 프로그램의 문장 생성과 그 뒤 대화를 모두 평균한 수락 확률에 적용된다.

거짓 그래프에서 두 도전의 응답을 같은 커밋먼트에 대해 모두 수락할 수 있다면 어떤 간선이 0과 1로 열려야 한다. 양자 응답에서 이 간선을 고르는 과정이 [건전성 증명](../paper/sections/zero_knowledge.tex)의 핵심이다.

| Lean 모듈 | 증명에서의 역할 |
| --- | --- |
| [`Arguments/Graph/ProverInstruments`](OwfCommit/Arguments/Graph/ProverInstruments.lean), [`Arguments/Soundness/SelectedWire`](OwfCommit/Arguments/Soundness/SelectedWire.lean), [`Arguments/Graph/ProverResponseLaw`](OwfCommit/Arguments/Graph/ProverResponseLaw.lean) | 중단을 포함한 간선 선택 전 실행의 분포를 계산하고, 응답 회로의 초기화된 블록과 출력 라벨에서 실제 비트열 응답의 분포를 도출한다. 거짓 입력과 생성된 양자 메모리의 상관관계가 유지된다. |
| [`Quantum/ResponseMeasurement`](OwfCommit/Quantum/ResponseMeasurement.lean), [`Recording/RecordedConflict`](OwfCommit/Recording/RecordedConflict.lean), [`Arguments/Soundness/CircuitSoundness`](OwfCommit/Arguments/Soundness/CircuitSoundness.lean) | 응답 레지스터에서 측정한 수락 확률에서 두 도전의 수락 투영을 구성한다. 간선 측정 하이브리드와 제어 개봉 실험을 연결하고, 관측된 공개 기록으로 제출 상태와 공격 분기를 정한다. 라벨을 보존하는 채널을 통해 결합성 실험의 실제 점수를 연결한다. |
| [`Arguments/Soundness/ChallengeSoundness`](OwfCommit/Arguments/Soundness/ChallengeSoundness.lean), [`Arguments/Soundness/NativeWireSoundness`](OwfCommit/Arguments/Soundness/NativeWireSoundness.lean), [`Arguments/Soundness/SequentialSoundness`](OwfCommit/Arguments/Soundness/SequentialSoundness.lean) | 간선별 충돌 질량과 하나의 균일 개봉 공격으로 한 라운드 수락 확률의 $1/2$ 초과분을 제한한다. 선택한 라운드의 수락 확률을 $p^\star$, 반복 전체의 수락 확률을 $s_k$라 하면 $2p^\star-1=s_k-2^{-k}$이다. $k=\max(1,\lceil\log_2 n\rceil^2)$에서 거짓 입력의 수락 확률이 무시 가능하다. |

[`Result.soundness_with_preparation`](OwfCommit/CircuitTheorems.lean)은 문장을 만드는 회로와 이후의 증명 장치를 따로 줄 때도 이 상계가 유지됨을 보인다. 생성기와 대화의 비용을 모두 센다.

### 영지식에서 도전 일치를 모의하는 방법

시뮬레이터는 증인을 받지 않고 도전을 미리 추측한다. 도전 0을 예상하면 주어진 그래프의 순열을, 도전 1을 예상하면 무작위 순환만 있는 그래프를 사용한다. [행렬 커밋먼트의 비교](OwfCommit/Simulation/MatrixSessionHybrid.lean)에서는 순환 위의 간선들에 같은 난수를 쓰고 그 밖의 커밋먼트를 하나씩 바꾼다. 각 단계의 오차는 비트 은닉성으로 제한된다. [순열 추출](OwfCommit/Arguments/Permutations/PermutationDecoder.lean)은 최대 $n$번 시도하고 실패하면 항등 순열을 쓴다. [균일 순열과의 차이](OwfCommit/Simulation/SampledHonest.lean)는 한 라운드당 $2^{-n}$ 이하이다.

응답을 보내는 단계까지 포함한 [순방향 계산](OwfCommit/Simulation/RoundSchedule/Schedule.lean)을 등거리 사상 $J$, 도전 일치 사영을 $P$라 하자. 임의의 사영 $Q$에 대해 위상 변환을 $S_Q=I+(i-1)Q$로 쓴다. [`oneRewind_apply`](OwfCommit/Simulation/QuantumRewinding.lean)는 다음 항등식을 보인다.

$$
S_{JJ^\dagger}S_P J
=(i-1)PJ+iJ(I-2J^\dagger PJ).
$$

은닉성으로 $J^\dagger PJ$가 $I/2$에 가까워진다. 따라서 두 번째 항은 작고, 첫 번째 항이 만드는 밀도 행렬은 일치한 가지의 정규화 전 밀도 행렬의 두 배다. [되감기 회로](OwfCommit/Simulation/RewindCircuit.lean)는 도전 일치 위상, 역실행, 초기 작업 공간 위상, 재실행 순서로 이를 구현한다. [한 라운드의 오차](OwfCommit/Simulation/VerifiedSimulation.lean)를 [반복 채널](OwfCommit/Quantum/RepeatedChannels.lean)에 따라 더하면 실제 검증자의 출력과 모의 출력 사이의 추적 거리 상계를 얻는다.

한 검증자에 대해 시뮬레이터 하나를 고른다. 문장 길이의 다항 상계를 고정하면 [같은 무시 가능한 오차](OwfCommit/Simulation/SourceSimulator.lean)가 그 범위 내의 모든 참 문장, 모든 유효한 증인, 사적 입력 및 참조계의 모든 초기 결합 상태에 적용된다. [시뮬레이터 비용](OwfCommit/Simulation/SimulatorCost.lean)에는 공개 입력의 변환과 순방향·역방향 회로가 모두 포함된다.

[순방향 회로에서 출발하는 구성](OwfCommit/Protocol/CheckedArgument.lean)는 두 폭과 순방향 회로만 출력하는 기계를 입력으로 받는다. [주소 분할](OwfCommit/Simulation/PhaseCompiler/Tree.lean)은 빌린 비트를 쓰는 다중 제어 연산을 다섯 정수로 나타낸다. [반복문](OwfCommit/Simulation/PhaseCompiler/Walk.lean)이 하위 작업 네 개를 처리하고, [역방향 순회](OwfCommit/Simulation/PhaseCompiler/Sweep.lean)가 X 게이트를 역순으로 출력한다. [출력 일치 정리](OwfCommit/Simulation/PhaseCompiler/Bits.lean)는 게이트 순서, 역연산 비트, 목록의 끝 표시까지 비교한다.

입력은 단항으로 쓴 두 폭과 종료 표시가 붙은 순방향 회로다. 이 입력이 `m`비트이면 [후처리기](OwfCommit/Simulation/PhaseCompiler/Assemble.lean)는 정지 명령까지 `5000*(m+1)^4+1`단계 안에 끝난다. [기계 연결](OwfCommit/Machines/StackPrograms/Pipe.lean)에 필요한 순서 복원은 `2*m+1`단계다. [총비용](OwfCommit/Simulation/PhaseCompiler/Endpoint.lean)는 구문 분석과 실제 되감기 회로 구성 및 실행까지 합한 비용이 공개 라운드 크기의 다항식 이하임을 보인다. [순방향 회로의 구성](OwfCommit/Simulation/Coherent/Normalized.lean)과 연결해 최종 시간 상계를 얻는다.

### 보유한 메시지와 별도 기록은 어떻게 다른가

검증자의 최종 메모리를 $D$, 참조계를 $E$라고 하자. [`readouts_of_secure_simulator`](OwfCommit/Simulation/RetainedOutput.lean)는 같은 오차가 $D$에 임의의 출력 채널을 적용한 뒤에도 유효함을 보인다. 참조계에는 항등 연산을 적용한다. [`record_entry`](OwfCommit/Simulation/RetainedFields.lean)는 메모리에 저장한 값이 같은 두 기저 원소 사이의 중첩을 그대로 유지하면서 그 값을 별도 고전 레지스터에 기록한다. 서로 다른 값에 걸친 중첩이 이미 없는 상태에서는 [`discard_record`](OwfCommit/Simulation/RetainedFields.lean)에 따라 사본을 버리면 원래 결합 상태를 얻는다. 실제 상태와 모의 상태가 모두 이 조건을 만족하면 [`classical_distance`](OwfCommit/Simulation/RetainedOutput.lean)에 의해 사본을 붙이기 전후의 추적 거리가 같다. 이 설명은 검증자가 보관한 고전 메시지에 적용된다. 메시지를 지워서 최종 상태가 같아지면 [그 상태만으로 과거의 한 비트를 복원할 수 없는 예](OwfCommit/Transcripts/Simulation/Recovery.lean)도 있다.

지워진 메시지까지 공개 기록으로 얻으려면 대화하는 동안 [별도 기록기](OwfCommit/Transcripts/Simulation/Basic.lean)를 붙인다. [`Watch.full_event`](OwfCommit/Circuits/Interactions/ContinuationWatch.lean)는 같은 사건 조건으로 선별한 비정규화 상태의 등식이다. [마지막 질의 변환](OwfCommit/Transcripts/Simulation/Terminal.lean)은 각 라운드의 실제 마지막 질의를 받을 때 전체 사건을 복원한다.

[유한 접두부 표](OwfCommit/Transcripts/Simulation/Log.lean)를 직접 생성하는 데에는 다항 시간 상계를 두지 않는다. [기록기를 붙인 검증자](OwfCommit/Circuits/Transcript/Basic.lean)는 실제 실행 중 각 마지막 질의의 공개 사건을 새로운 레지스터에 쓴다. [이 장치를 모의](OwfCommit/Circuits/Transcript/Accurate.lean)하면 기록을 포함하는 결합 상태를 얻는다. 동일한 표본으로 각 사건 목록의 비정규화 상태, 온라인 관찰 결과와 참조계가 포함된 보유 상태를 비교한다. 해독 실패 확률도 같은 무시 가능한 상계 이하다.

[차원 선택기](OwfCommit/Circuits/PrivateRegisters/Select.lean)는 공개 이진 차원값을 입력받는다. 사적 차원이 2의 거듭제곱이면 해당 검증자의 확장 회로를 실행한다. 그 외에는 원래 모형이 모든 호출에서 응답을 거절하고 사적 상태를 건드리지 않는다. 이때는 [사적 입력과 참조계의 결합 상태를 유지](OwfCommit/Circuits/PrivateRegisters/BypassMarginal.lean)하며 응답을 내지 않는 1차원 장치로 기록을 생성한다. [임의의 유한 차원에 대한 모의 실행](OwfCommit/Circuits/PrivateRegisters/Complete.lean)에서 이 두 경우를 합친다. [사건 목록별 등식](OwfCommit/Circuits/PrivateRegisters/Event.lean)은 실제 기록기의 출력과 원래 대화의 비교이고, 실제와 모의 상태 사이에는 앞서 얻은 추적 거리 오차가 있다.

[회로 주정리](OwfCommit/CircuitTheorems.lean)는 별도 기록을 검증자의 보유 상태와 참조계에 붙인 채로 모의한다. [시간 증명](OwfCommit/Circuits/Printing/Clock.lean)은 생성, 게이트 조회와 실행, 기록 판독을 포함한다. 임의의 후처리에 대해서는 추적 거리의 상계를 옮길 수 있다. 그 후처리까지 다항 시간에 수행하려면 별도의 계산 비용 상계가 필요하다.

## 정리를 적용하는 예제

* [주요 결론](checks/Claims.lean)은 전제와 결론을 직접 적고 공개 정리를 적용한다.
* [문자열 예제](checks/Strings.lean)는 빈 문자열과 양의 길이에서 위치를 뽑는 과정을, [공개 길이 예제](checks/ExternalLength.lean)는 외부에서 결정한 길이의 조건을 다룬다.
* [NP 예제](checks/NPReduction.lean)는 문장이 증인 끝에 참 비트 하나를 붙인 것과 같은지 판정하는 기계로부터 그래프 환원을 얻는다.
* [기록 예제](checks/TranscriptLogging.lean)와 [회로의 기록 예제](checks/TranscriptSecurity.lean)는 최종 메모리와 별도 기록이 있는 경우에 비교하는 상태를 보여 준다.
