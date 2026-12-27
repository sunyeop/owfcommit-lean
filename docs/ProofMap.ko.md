# 원고와 Lean의 증명 대응표

원고 교정본의 각 증명 단계를 [lean-v3](https://github.com/sunyeop/owfcommit-lean/tree/lean-v3)의 정의와 정리에 연결한다. [서론](../paper/sections/introduction.tex#L32-L115)에 제시한 두 가지 계산 모형을 구분하고, 방법이나 매개변수가 달라지는 지점은 해당 식까지 비교했다.

**주요 구성과 환원 방식은 같다.** 두 단계 트리, XOR 공유, 측정 전후를 비교하는 결합성 환원, 해밀턴 순환 논증과 양자 되감기를 모두 확인할 수 있다. 세부 증명에는 차이가 있다. 기록 횟수와 오차 상수가 다르고, 인용된 결과의 특수한 경우를 직접 증명하거나 구현에 맞춰 다시 분해한 곳도 있다. 일방향함수의 존재는 두 경우 모두 가정이다.

| 먼저 확인할 질문 | 원고와 Lean의 관계 | 확인할 곳 |
| --- | --- | --- |
| 같은 커밋먼트와 같은 가정에서 출발하는가 | 핵심 구조를 유지하며 함수의 부호화와 짧은 길이 처리까지 명시한다. | [1절](#map-1), [2절](#map-2) |
| 트리의 은닉성과 후보 수를 어떻게 보이는가 | 확률 및 귀납의 핵심은 같고 추정식과 상수에 차이가 있다. | [3절](#map-3) |
| 결합성 환원이 같은가 | 유효 개봉에서 출발해 기록과 추출을 사용하는 흐름이 같다. 최종 오차를 제어하는 유한 매개변수는 다르다. | [4절](#map-4), [5절](#map-5), [6절](#map-6) |
| NP 논증도 같은가 | 그래프의 재명명, 두 도전, 측정 하이브리드, 추측과 되감기를 사용한다. 관계 판정기에서 그래프 환원까지 전개한다. | [7절](#map-7) |
| 문자열의 길이를 입력으로 받으면 어떤 점이 달라지는가 | 원고는 길이 자체를 입력으로 둔다. Lean은 초기 입력과 실제 실행 횟수를 별도로 다룬다. | [8절](#map-8) |
| 유한 제어와 균일 양자 회로는 무엇을 보존하는가 | 일방향성 가정과 보안 실험을 옮기는 방향, 모의 실행의 효율성, 공개 기록의 범위를 구분한다. | [9절](#map-9), [측정과 제어](#map-ports), [대화 전 게이트 목록](#map-fixed), [측정 결과 판독](#map-open) |

## 최종 정리에서 출발하는 방법

[유한 제어 모형의 주정리](../lean/OwfCommit/Theorems.lean#L119-L133)은 세 가지 결론을 묶는다. [균일 양자 회로 모형의 주정리](../lean/OwfCommit/CircuitTheorems.lean)는 같은 프로토콜을 회로로 표현한 참가자에게 적용한다. 화살표는 중간 선언을 생략한 호출 순서다. Lean의 공통 접두사 `OwfCommit.`은 생략했다.

* [비트 정리](../paper/sections/introduction.tex#L34-L63)는 `Theorems.commitments_and_zk` → [`FixedExecution.commitment`](../lean/OwfCommit/Model/FixedExecution.lean#L36-L52) → 정직한 실행과 [`ProtocolSecurity.collapse_binding`](../lean/OwfCommit/Protocol/ProtocolSecurity.lean#L53-L66)으로 따라간다.
* [문자열 따름정리](../paper/sections/assembly.tex#L161-L227)는 [`Theorems.string_commitment`](../lean/OwfCommit/Theorems.lean#L51-L60) → [`StringCommitment.security_of_generated_length`와 `StringCommitment.security_of_bit_commitment`](../lean/OwfCommit/Strings/Security.lean#L101-L117)로 이어진다.
* [NP 정리](../paper/sections/introduction.tex#L65-L91)는 [`Theorems.np_argument_with_readouts`](../lean/OwfCommit/Theorems.lean#L67-L71)와 [`Theorems.np_argument`](../lean/OwfCommit/Theorems.lean#L38-L39)를 거쳐 [`NPArguments`](../lean/OwfCommit/Protocol/NPArguments.lean)에서 구체적인 관계와 환원기에 적용된다.

같은 결론을 주는 정리가 여러 개 있어 파일명이나 import만으로는 실제 증명 경로를 알기 어렵다. 이 문서에서는 선언의 본문 참조를 따라가며 주정리의 증명과 비교용 정리를 구분했다. 마지막 절에 [재현 방법과 판독 한계](#map-trace)를 정리했다.

<a id="map-1"></a>

## 1. 일방향함수와 표적 충돌 저항성

역상 성공 조건, 표적을 먼저 정하는 순서, 공통 XOR 이동에 따른 손실은 원고와 같다. 기초 해시의 근거는 다르다. [원고](../paper/sections/tcr.tex#L20-L33)가 Rompel·Katz–Koo·Song을 인용한 자리에 Lean은 구체적 해시와 자체 환원 증명을 둔다. 인용된 증명과의 단계별 동일성은 이 대조의 범위 밖이다.

### 일방향성 가정과 양자 실험

[원고의 OWF 정의](../paper/sections/preliminaries.tex#L19-L37)와 [inversionProbability](../lean/OwfCommit/Model/PostQuantumOWF.lean#L25-L60)는 균등한 $x$에서 $f_n(x')=f_n(x)$인 모든 원상을 성공으로 센다. 중단·길이 오류는 `none`으로 처리한다. [Theorems.commitments_and_zk](../lean/OwfCommit/Theorems.lean#L115-L133)은 $n=0$까지 정확한 출력을 내는 단일 고전 기계와 각 `FairTapeMachine.Code`의 무시 가능한 성공률을 요구한다. 출력 폭의 다항 상계는 [of_evaluator](../lean/OwfCommit/Theorems.lean#L77-L97)가 실행 시간에서 얻는다. [무시 가능성](../lean/OwfCommit/Commitment/GapAsymptotics.lean#L18-L27)은 모든 $k$에 대해 결국 $(n+1)^{-k}$ 미만이라는 조건과 동치다. 이 주정리는 명시된 균일 기계 모형에서 성립한다.

[원고의 가역 함수 평가](../paper/sections/preliminaries.tex#L62-L67)는 별도 [access](../lean/OwfCommit/Circuits/Simulation/Oracle.lean#L147-L165)에서 `Evaluated f`로부터 구현된다. [U_sq와 U_adjoint](../lean/OwfCommit/Circuits/Simulation/OracleUnitary.lean#L49-L65)는 $U_f^2=I$와 $U_f^\dagger=U_f$를 보인다. 원고는 제어형에 순방향 호출을 두 번 쓴다. Lean은 $(b,x)\mapsto b\land f_n(x)$의 [회로를 합성](../lean/OwfCommit/Circuits/Simulation/OracleControl.lean#L40-L83)한다. [controlled_joint](../lean/OwfCommit/Circuits/Simulation/Oracle.lean#L117-L134)는 서로 다른 제어 비트 사이의 비대각항과 참조계도 다룬다.

[은닉성과 결합성](../paper/sections/preliminaries.tex#L69-L133)의 양화 순서는 [CommitmentGames](../lean/OwfCommit/Model/CommitmentGames.lean#L66-L119)에 나타난다. 은닉 오차 하나가 모든 수신자에 적용되고, 결합 오차는 송신자와 구별자를 묶은 프로그램마다 정한다. `challengeState`는 양쪽 색인의 유효성을 검사하고 측정 시 비트 간 교차항만 지운다. 증인까지 측정하거나 유효 상태로 재정규화하지 않는다.

[반사 보조정리](../paper/sections/preliminaries.tex#L135-L164)와 [ReflectedHistory.bound](../lean/OwfCommit/Quantum/ReflectionBound.lean#L58-L109)는 직교성으로 두 방향의 교차항을 구하고 코시–슈바르츠로 $2|d|\le\sqrt{\alpha p_{\rm tr}}$를 얻는다. $p_{\rm tr}\le\alpha$이므로 $\alpha=0$도 포함한다. [실제 개봉 판독](../lean/OwfCommit/Circuits/Realization/PhysicalReadout.lean#L497-L520)은 표적의 해시가 기록과 일치할 때 선택한 비트의 수락 확률 차이를 제곱해 충돌 확률과 연결한다.

### 기초 해시와 두 단계 환원

원고는 $f_n(x)$를 폭 $v(n)$까지 0으로 채우고 입력의 여분을 버린다. Lean은 먼저 [출력 폭을 계산할 수 있는 함수로 정규화](../lean/OwfCommit/OneWayness/Normalization/Normalize.lean#L41-L64)한다. 새 함수의 출력이 같으면 원래 함수의 출력도 같다. [공개 폭](../lean/OwfCommit/Hashing/LengthPreserving/Size.lean#L13-L41)은 엄격히 증가하며 정규화한 출력 길이와 $(n+1)^3$을 모두 상계한다. [길이 보존 단계](../lean/OwfCommit/Hashing/LengthPreserving/Field.lean#L44-L59)에서는 원고처럼 균등 접두사와 0 패딩을 쓰고 매개변수 $n$을 유지한다. 원고는 성공률이 같다고 설명한다. Lean의 [reduction](../lean/OwfCommit/Hashing/LengthPreserving/Game.lean#L32-L67)은 필요한 방향인 $\Pr[\text{패딩 함수 역산}]\le\Pr[\text{패딩 전 함수 역산}]$를 증명한다.

[한 비트 압축](../lean/OwfCommit/Hashing/TargetReduction/Core.lean#L17-L45)은 아핀 변환으로 입력을 여러 블록으로 펼치고 블록별 함수값을 선형 해시한 뒤 다시 선형 압축한다. [family](../lean/OwfCommit/Hashing/TargetReduction/Packet.lean#L18-L64)는 폭과 임계값의 모든 조합에서 독립 키로 압축을 반복해 결과를 이어 붙인다. [selected와 combine](../lean/OwfCommit/Hashing/TargetReduction/Family.lean#L16-L39)은 분석에서만 유리한 조합을 고른다. [quantitative와 reduce](../lean/OwfCommit/Hashing/TargetReduction/Reduction.lean#L29-L57)는 각 역다항 정밀도에서 응답 분포를 균일하게 근사할 수 있다는 `Ready` 조건을 쓴다. 응답을 한 번만 호출하고 압축 깊이 $L$에 따른 예외항 $6L\,2^{-(n+1)}$과 다항 선택 손실을 반영한다. 충돌률이 무한히 많은 $n$에서 역다항 이상이면 균일 역산 기계 하나의 성공률 역시 무한히 많은 $n$에서 역다항 이상이다.

[원고의 블록 증폭](../paper/sections/tcr.tex#L35-L63)처럼 [블록 수와 추첨 범위](../lean/OwfCommit/Hashing/ShiftedTargetHash.lean#L243-L279)는 $m=\lceil n/(d-e)\rceil$, $\bar m=2^{\lceil\log_2 m\rceil}$이다. 압축 폭은 $g=md-me\ge n$이다. [baseExperiment와 realTrial](../lean/OwfCommit/Hashing/ShiftedTargetHash.lean#L117-L132)은 균등 표적 $y$를 키보다 먼저 뽑고 $s=x_i\oplus y$를 공통 이동으로 쓴다. [trial_eq_map](../lean/OwfCommit/Hashing/ShiftedTargetHash.lean#L153-L189)은 각 유효 번호에서 $K,x$와 보유 상태를 고정해도 이동이 균등함을 보인다. 범위 밖 번호는 실패하고, 충돌 시 적어도 한 블록이 달라지므로 [환원 성공률](../lean/OwfCommit/Hashing/ShiftedTargetHash.lean#L204-L239)은 원래 성공률의 $1/\bar m$ 이상이다. 별도의 [gap_lower](../lean/OwfCommit/Hashing/TargetReduction/Security.lean#L48-L54)에 따르면 이 기초 해시는 이미 $d-e\ge n+1$이라 $n\ge1$에서 $m=1$이다.

[programGame](../lean/OwfCommit/Binding/Reduction/UniformCollisionBackend.lean#L68-L89)은 [원고의 게임](../paper/sections/tcr.tex#L7-L18)처럼 표적을 먼저 측정한 뒤 독립 키를 뽑고 같은 실행의 사적 상태를 응답에 넘긴다. 성공 조건은 $x'\ne x$와 $H_{n,K}(x')=H_{n,K}(x)$이다. 별도 [construction](../lean/OwfCommit/Hashing/TargetReduction/Security.lean#L92-L107)의 [ChosenTarget](../lean/OwfCommit/Hashing/TargetReduction/Security.lean#L32-L44)은 `TwoStage`를 요구한다. 허용된 키 입력 계산과 정밀도마다 [Runs](../lean/OwfCommit/Recording/ResponseSampler/Mix.lean#L27-L34)를 만족하는 한 프로그램이 충분히 큰 모든 길이에서 결합분포를 근사해야 한다. 커밋먼트 주정리는 [실제 응답 구현](../lean/OwfCommit/Protocol/Construction/Responses.lean#L51-L60)을 [표적 환원](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L83-L92)에 대입해 [binding](../lean/OwfCommit/Protocol/ProtocolSecurity.lean#L53-L63)을 얻는다. 이 결과만으로 모든 QPT 쌍이 `TwoStage`를 만족한다고 결론 낼 수는 없다.

### 해시와 은닉 오차

[원고의 Toeplitz 증명](../paper/sections/preliminaries.tex#L186-L207)과 [diagonal_surjective](../lean/OwfCommit/Hashing/NativeToeplitz.lean#L120-L157)는 첫 비영 좌표를 피벗으로 행을 차례로 푼다. 주정리는 [uniformCollisions](../lean/OwfCommit/Hashing/NativeToeplitz.lean#L204-L229)로 서로 다른 두 입력의 충돌확률 $2^{-\alpha}$를 얻는다. 여분의 시드 비트와 $\alpha=0$도 포함한다. [한 비트 마스크](../lean/OwfCommit/Commitment/ToeplitzMask.lean#L43-L66)의 충돌확률은 정확히 $1/2$다. 은닉 증명에 필요한 조건은 출력쌍의 결합 균등성보다 약하다.

[원고의 은닉 보조정리](../paper/sections/tcr.tex#L65-L82)는 조건부 충돌확률과 잔여 해시 보조정리를 쓴다. [totalVariation_law_le](../lean/OwfCommit/Commitment/MaskHiding.lean#L112-L157)는 각 원상 집합에서 마스크 부호합의 2차 모멘트를 2-보편성으로 제한해 같은 상계 $\sqrt{2^{\ell_{\rm out}}/2^N}=2^{-g/2}\le 2^{-n/2}$를 직접 얻는다. [copyBound_of_phases](../lean/OwfCommit/Trees/TreeArgument.lean#L84-L109)는 이를 분기까지 포함한 대화에 적용하고 [quantumView_le_of_classical](../lean/OwfCommit/Commitment/ReceiverSimulation.lean#L119-L131)은 전체 오차를 참조계가 포함된 수신자 상태로 옮긴다.

<a id="map-2"></a>

## 2. 두 단계 트리와 비트 커밋먼트의 구성

[원고의 구성](../paper/sections/construction.tex#L4-L26)은 주어진 일방향함수 $f$에서 출발한다. [Theorems.commitments_and_zk](../lean/OwfCommit/Theorems.lean#L119-L133)이 쓰는 [ProtocolConstructionEndpoint.protocol](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L36-L56)은 공개 해시 인덱스와 정규화한 함수로 [PublicTheorem.protocol](../lean/OwfCommit/Protocol/PublicTheorem.lean#L17-L31)을 만든다. [Normalized](../lean/OwfCommit/OneWayness/Normalization/Normalize.lean#L41-L64)는 모든 입력에서 평가가 끝나고 출력 폭을 계산할 수 있는 함수 $\tilde f$를 준다. $\tilde f(x)=\tilde f(y)$이면 $f(x)=f(y)$이며 일방향성도 보존한다. 따라서 아래의 $d_f(n)$은 실제 트리에 공급한 함수의 출력 폭이다. 정규화 과정에서 출력 폭이 바뀔 수 있다.

### 임계값과 실행 순서

[원고의 표와 격자](../paper/sections/construction.tex#L30-L82)에 맞춰 [ThresholdParameters](../lean/OwfCommit/Trees/ThresholdParameters.lean#L17-L27)는 $L=\lceil\log_2 n\rceil$, $k=\max(1680,L)$, $k_j=k+37(L-j)$로 둔다. [widths와 tree](../lean/OwfCommit/Trees/ThresholdParameters.lean#L177-L191)는 첫 좌표에 1을 더해 $t\in\{1,\ldots,n\}$을 얻고, 루트의 $N$개 자식 아래 [각 노드가 자식 7개를 갖는 트리](../lean/OwfCommit/Trees/NativeHonestTree.lean#L877-L886)를 $L$층 둔다. 잎은 $N7^L$개다. [gridIndex](../lean/OwfCommit/Trees/ProtocolGrid.lean#L20-L35)는 $n7^L(N+1)$개 선택지를 전단사로 열거한다. 루트 좌표가 가장 빨리 변하고 내부 좌표 중 $\beta_1$이 7진수의 최하위 자리다. 원고의 나열 순서대로 $\beta_1$을 먼저 비교하는 사전식 순서와는 내부 좌표의 우선순위가 다르다.

[잎과 내부 노드](../lean/OwfCommit/Trees/ThresholdParameters.lean#L49-L81)의 해시 출력 길이는 원고와 같다. 잎에서는 $t$와 $n-t$에서 각각 $2L+4$를 빼고 음수는 0으로 자른다. 내부에서는 $v=7k_{j-1}$이고 두 길이는 $(\beta_j+1)(k_{j-1}-1)-3$과 $(7-\beta_j)(k_{j-1}-1)-3$이다. 루트에서는 $a=\beta$ 또는 $N-\beta$로 두고 $((42a+N)k)\mathbin{\mathrm{div}}42$를 쓴다. [rootHash_floor](../lean/OwfCommit/Trees/ThresholdParameters.lean#L83-L95)가 이 값과 [원고의 바닥함수](../paper/sections/construction.tex#L154-L164)의 일치를 증명한다. 예외 처리에는 차이가 있다. [Family.gap](../lean/OwfCommit/Hashing/NativeTargetHash.lean#L47-L53)이 모든 $n$에서 압축 간격 $\ge n$을 보장하므로 [schedule](../lean/OwfCommit/Trees/ProtocolGrid.lean#L324-L357)은 $k_0<n$만 검사한다. 실패하면 [한 번에 비트를 직접 보내고](../lean/OwfCommit/Commitment/SharedCommitment.lean#L173-L196) 공개한 비트와 대조한다.

### 노드의 대화형 해싱과 개봉

[원고의 IH](../paper/sections/construction.tex#L84-L119)에서 길이 $7v$인 라벨은 $7v-\alpha$비트 시드와 $\alpha$비트 해시의 연결이다. [matrixHash](../lean/OwfCommit/Extraction/NativeIHSource.lean#L101-L111)는 토플리츠 대각선과 평행이동에 필요한 비트만 읽는다. $\alpha=0$이면 라벨 전체가 시드다. [process와 exchanges](../lean/OwfCommit/Trees/NativeHonestTree.lean#L28-L53)는 송신자부터 시작하는 인터페이스에 맞춰 삼각 행 하나를 $(\varnothing,h_i)$와 $([c_i],\varnothing)$ 두 교환으로 기록한다. 행을 해독하고 내적을 계산한 뒤 다음 좌표로 진행한다. [lookup_honest](../lean/OwfCommit/Hashing/InteractiveHashing.lean#L32-L79)는 뒤의 자유 좌표에서 역대입해 원래 라벨을 복원한다. [localRun_opening](../lean/OwfCommit/Trees/NativeHonestTree.lean#L195-L239)은 이 등식을 실제 기록의 검증 결과로 옮긴다.

[첫 단계와 둘째 단계](../paper/sections/construction.tex#L166-L189)는 [code](../lean/OwfCommit/Trees/ThresholdParameters.lean#L234-L248)에서 서로 다른 순서로 실행된다. [firstSources, firstParents, secondOrder](../lean/OwfCommit/Binding/NativeTape.lean#L141-L151)는 첫 단계에 모든 잎을 먼저 처리한 뒤 부모들을 후위 순회하고, 둘째 단계에는 각 하위 트리를 끝낸 뒤 다음으로 간다. 잎의 함수값과 입력은 [0으로 패딩](../lean/OwfCommit/Trees/ThresholdParameters.lean#L193-L214)한다. [Tree.verify](../lean/OwfCommit/Opening/HonestOpening.lean#L39-L48)는 두 라벨과 원상 관계를 모두 확인하며, 부모에서는 자식 출력들을 순서대로 이어 붙여 라벨을 재검사한다. 해시가 비어도 원상 검사는 남는다. [normalCode](../lean/OwfCommit/Trees/ProtocolGrid.lean#L189-L211)는 변형별로 길이가 다른 송신자 난수 테이프를 최댓값에 맞추고 필요한 접두부만 읽는다.

### 분기, 공유와 정확성

[비트 구성](../paper/sections/bit_protocol.tex#L8-L39)의 순서는 [copy_transcript_parts](../lean/OwfCommit/Commitment/TwoPhaseCommitment.lean#L639-L651)에 그대로 나타난다. $p_1=d^{(1)}\oplus\sigma$ 뒤에 키가 오고, $H_K(\sigma)$ 뒤에 분기 비트가 온다. 첫 분기는 시드와 $b\oplus h(\sigma)$를 보내고 나머지 시간을 빈 교환으로 채운다. 둘째 분기는 [checkedFirst](../lean/OwfCommit/Commitment/TwoPhaseCommitment.lean#L208-L218)로 첫 개봉과 해시를 확인한 뒤 $p_2=d^{(2)}\oplus(b,0^{N-1})$를 보낸다. [decode](../lean/OwfCommit/Commitment/TwoPhaseCommitment.lean#L271-L297)는 첫 분기에서 $(b,\sigma)$로 해시와 마스크를 검사한다. 둘째 분기에서는 트리를 다시 직렬화해 앞선 개봉과 대화 기록에 대조하고 둘째 마스크까지 확인한다.

[반복과 XOR 공유](../paper/sections/bit_protocol.tex#L41-L58)에서는 [honestShares](../lean/OwfCommit/Opening/HonestOpening.lean#L113-L136)가 나머지 공유 비트를 뽑고 첫 비트를 패리티로 결정한다. 각 성분은 [logSquaredRounds](../lean/OwfCommit/Arguments/Soundness/SequentialSoundness.lean#L159-L166)가 정한 $\max(1,L^2)$회 동안 같은 공유 비트를 쓴다. [decodeCopies](../lean/OwfCommit/Commitment/SharedCommitment.lean#L152-L166)는 모든 복사본을 해독해 각 성분의 첫 복사본에서 공유 비트를 읽는다. 검증자는 성분 내부의 일치와 전체 XOR을 확인한다. [copyCode](../lean/OwfCommit/Commitment/TwoPhaseCommitment.lean#L626-L637)가 실제 대화에서 정직한 개봉을 복원하고, [Copies.perfectlyCorrect](../lean/OwfCommit/Commitment/SharedCommitment.lean#L468-L493)가 이를 전체 복사본에 적용한다. [공개 중단 규칙을 포함한 정확성](../lean/OwfCommit/Protocol/PublicTheorem.lean#L29-L31)은 정직한 대화가 중단되지 않는다는 사실까지 쓴다. [정직한 실행의 비용](../lean/OwfCommit/Protocol/HonestImplementation/Timing.lean#L25-L54)은 송신·응답·개봉·검증의 [네 기계](../lean/OwfCommit/Protocol/HonestImplementation/Machines.lean#L105-L116)별로 산정하고 각각 최악 실행 시간의 다항 상계를 증명한다.

<a id="map-3"></a>

## 3. 트리의 통계적 분석

[원고의 표기](../paper/sections/statistics.tex#L4-L23)에서 은닉성에는 잘 고른 임계값 하나가 필요하고, 결합성에 쓰는 후보 수와 두 출력 확률은 각 임계값에서 상계한다. 전체 실험에서는 완료 분기의 원래 질량을 쓴다. Haitner 등의 정의 6.3에서 조건부 충돌확률의 제곱근을 평균한 값은 각 기록 $v$의 결합질량 벡터 노름을 더한 $A=\sum_v\sqrt{\sum_x p_v(x)^2}$이다. 중단의 기여는 0이고, 증인이 여럿이어도 같은 출력은 한 번만 센다.

### 3.1. 시드가 있는 해시와 상호작용 해시

[추출 보조정리](../paper/sections/statistics.tex#L28-L62)의 핵심 등식은 [centered_sq와 extraction](../lean/OwfCommit/Trees/SeededTreeHiding.lean#L121-L163)에 그대로 있다. Lean은 쌍별 독립에서 필요한 성질인 서로 다른 입력의 정확한 충돌률 $2^{-\alpha}$만 요구한다. [NativeToeplitz.uniformCollisions](../lean/OwfCommit/Hashing/NativeToeplitz.lean#L189-L228)는 차이에 대한 선형 사상의 원상 수를 센다. 중심화한 제곱합에 코시–슈바르츠를 적용해 총변동거리의 상계 $\frac12\sqrt{2^\alpha-1}\,A$를 얻고, [label_collision_le_of_slack](../lean/OwfCommit/Trees/SeededTreeHiding.lean#L165-L218)는 $A\le 2^{-(\alpha+3)/2}$에서 라벨의 충돌확률 제곱근 평균을 $\sqrt{2}/\sqrt{2^q}$로 제한한다. 후보 계산에서는 [labelDensity_le](../lean/OwfCommit/Trees/ParentLabels.lean#L32-L56)가 시드와 후보 튜플의 곱집합 크기에서 시드 수를 소거해 $2^{-\alpha}|B|$를 준다.

[원고의 IH 인용 네 곳](../paper/sections/statistics.tex#L64-L91)에 해당하는 부등식과 균등성은 Lean에서 실제 삼각형 행 절차에 대해 증명한다.

- 보조정리 6.9의 인자 $2^{(q-k')/2}$는 [Root.collision_le](../lean/OwfCommit/Trees/SeededTreeHiding.lean#L488-L525)에서 각 행의 두 응답으로 질량을 나누고 $\sqrt2$씩 곱하는 귀납으로 나온다. 보조정리 3.5는 균등 라벨에서 공개 기록을 고정하면 모든 인덱스의 가중치가 같다는 [uniform_fixed](../lean/OwfCommit/Trees/SeededTreeHiding.lean#L376-L391)로 구현한다.
- 보조정리 6.10을 대신하는 [one_step](../lean/OwfCommit/Binding/TriangularMean.lean#L171-L208)은 패리티 부호합의 제곱평균으로 크기 $u$인 목록의 다음 기대 크기를 $(u+\sqrt u)/2$로 제한한다. [trialMean_le와 potential_upper](../lean/OwfCommit/Binding/TriangularMean.lean#L310-L347)는 남은 행 수에 대한 귀납으로 $18+2^{k'+1}\rho$를 얻는다. 실제 호출되는 `mean`은 $24+2^{k'+1}\rho$ 이하이다. 원고의 엄격부등식은 앞의 더 작은 상수에서 따라온다.
- 보조정리 3.7에 대응하는 [two와 fixedSet](../lean/OwfCommit/Binding/TriangularTwo.lean#L163-L224)은 가능한 경우 $\lceil\log_2|\Gamma|\rceil$행에서 목록의 기댓값을 26 이하로 묶고, 남은 $r$행에서 [서로 다른 쌍의 생존 확률](../lean/OwfCommit/Binding/TriangularPairs.lean#L280-L289)을 쌍마다 $2^{-r}$로 센다. 먼저 $52\sqrt{2^{k'}\rho}$를 얻고, 원고 형식으로 넘길 때 $q^4$를 허용해 $c_{\rm IH}=52$를 쓴다. [run_le_deterministic](../lean/OwfCommit/Binding/CausalIH.lean#L122-L152)은 각 도달 상태에서 측정 송신자의 기대 보상을 최적 결정론적 응답 트리의 값으로 상계한다. 고전 송신자가 양자 송신자의 분포 전체를 재현해야 한다는 가정은 없다.

### 3.2. 두 덮개의 교집합과 은닉성

[임계값 선택](../paper/sections/statistics.tex#L99-L162)은 인용된 보조정리 6.13의 이진 구간 분할을 [exists_source_threshold](../lean/OwfCommit/Extraction/SourceBucket.lean#L76-L100)의 비둘기집 원리로 증명한다. $t=1$이면 첫 집합은 전체이다. 일곱 자식에서 두 이항 누적분포의 차를 [미분과 적분](../lean/OwfCommit/Commitment/OverlapBound.lean#L152-L175)으로 계산한다. 원고의 단봉성과 대칭을 쓰는 대목에서 [bin_lower](../lean/OwfCommit/Commitment/OverlapBound.lean#L30-L65)는 일곱 구간과 각각을 $1/56$씩 확장한 구간에 대해 양 끝까지의 거리를 변수로 다항식을 전개해 비음성을 검사한다. 같은 두 하한 $34560/7^6$, $15\cdot25^2\cdot31^4/56^6$에서 $7/24$, $7/25$를 얻고 [exists_source_grid](../lean/OwfCommit/Commitment/OverlapInduction.lean#L327-L361)는 모든 층에서 교집합 질량 $\min(2^j/n,1/14)$ 이상을 보장한다. 여섯 자식 이하에서는 극한 비율이 $15/8$ 이하라는 최소성 논평은 이 증명에 쓰이지 않는다.

[교차 실행과 노드별 귀납](../paper/sections/statistics.tex#L166-L260)에서 원고는 각 시점 이후 가능한 최대 기대값의 곱을 초마팅게일로 본다. Lean은 유한 응답의 최댓값을 쓰고 [collision_le_product](../lean/OwfCommit/Commitment/InterleavedHiding.lean#L244-L288)에서 실행 트리에 대한 역방향 귀납으로 같은 곱 상계를 얻는다. 첫 단계는 [first_attains](../lean/OwfCommit/Commitment/RecursiveHiding.lean#L305-L327), 둘째는 양의 질량을 가진 첫 개봉 뒤의 [second_attains](../lean/OwfCommit/Opening/OpenedRecursion.lean#L287-L336)이다. [leaf_posterior](../lean/OwfCommit/Opening/OpenedRecursion.lean#L145-L172)는 함수값이 같은 원상들의 공통 우도를 약분한다. 원천 해시 폭은 각각 $t$와 $n-t$에서 $2L+4$를 뺀 뒤 0을 하한으로 둔다. 해시 폭 0은 [별도로 처리](../lean/OwfCommit/Trees/NodeProtocol.lean#L260-L285)한다. 부모에서는 소속 패턴별로 선택된 자식에 $2^{-(k'-1)/2}$, 나머지에 1을 적용해 [3비트 여유](../lean/OwfCommit/Commitment/ParentHiding.lean#L230-L267)를 확보한 뒤 노름의 볼록성으로 패턴들을 섞는다.

[루트 정리](../paper/sections/statistics.tex#L262-L340)의 $\beta,\gamma_1,\gamma_2$ 반올림과 $\delta k\ge120$에서 나오는 [두 단계의 $3N$ 여유](../lean/OwfCommit/Trees/NativeRootHiding.lean#L22-L95)가 일치한다. [lower_tail](../lean/OwfCommit/Trees/NativeRootHiding.lean#L118-L157)은 독립 베르누이 변수에 mathlib의 준가우스 모멘트생성함수 부등식을 적용한다. [distance_to_uniform_le](../lean/OwfCommit/Trees/SeededTreeHiding.lean#L400-L418)는 실제 공개 주변분포를 유지하기 위해 수축성을 두 번 써서 $2\eta$를 얻는다. 따라서 $\varepsilon_h=\exp(-\delta^2 N/32)+2^{-3N/2}$이다. [Evidence.bound와 hides](../lean/OwfCommit/Commitment/PrefixHiding.lean#L560-L591)는 첫 개봉의 원래 질량으로 둘째 단계를 합치고 마스크 변경 비용 $2\varepsilon_h$를 보인다. [Phases.bounds](../lean/OwfCommit/Binding/Reduction/StoppedSecurity.lean#L27-L51)는 실제 일정에서 첫 단계 총변동거리와 둘째 단계 검사값 차이를 전달한다. 양자 수신자와 참조계는 고전 기록별 분기 상태의 트레이스를 이용해 [quantumView_le_of_classical](../lean/OwfCommit/Commitment/ReceiverSimulation.lean#L89-L131)에서 처리한다. 주정리에는 $k_0<n$인 정상 길이에서 도출한 [공개 중단과 반복을 포함한 은닉성](../lean/OwfCommit/Commitment/PublicHiding.lean#L97-L101)이 들어간다.

### 3.3. 두 단계에서 세는 대상

[첫 단계](../paper/sections/statistics.tex#L342-L403)는 원천마다 기록한 최대 두 인덱스를 고정한다. [record_product_le](../lean/OwfCommit/Trees/SubtreeTupleLaw.lean#L207-L257)는 각 자식 직전 이력에서 조건부 기댓값을 반복 적용한다. 자유 위치가 $w$개인 선택 $J$개에 대해 튜플 수의 기댓값은 $J32^{m-w}2^{wk'}$ 이하이다. [internal_ceiling과 root_ceiling_lt](../lean/OwfCommit/Binding/SecondPhase/ParentBudget.lean#L48-L70)는 내부 출력 폭 $k'-37$, 해시 폭 $(w+1)(k'-1)-3$에서 32를 유지하고 루트에서 $\binom N\beta\le2^N$과 정수 나눗셈 $\lfloor Nk/42\rfloor$로 25 미만을 얻는다. 고정 목록의 XOR 전단사와 마스크 후 32 이하는 [mask_card와 fixed_masked_le](../lean/OwfCommit/Recording/Roots/RootCandidateMean.lean#L98-L165)가 따로 보인다. 주정리는 [candidateMean_le](../lean/OwfCommit/Recording/Coverage/RecordedRootMean.lean#L62-L101)에서 실제 기록의 크기와 안정성을 확인하고 [mean_lt](../lean/OwfCommit/Recording/Roots/RootCandidateMean.lean#L44-L93)를 적용해 25 이하를 쓴다.

[둘째 단계와 따름정리](../paper/sections/statistics.tex#L405-L499)에서는 $\Delta_3=2L+4+k_0+2$이다. [light_iff_real과 light_card](../lean/OwfCommit/Binding/SecondPhase/SecondSourceCount.lean#L29-L71)는 실수 비교 $|f^{-1}(y)|<2^n/2^{t+\Delta_3}$에서 출발해 해시 폭 0이면 원상 집합이 비게 되는 경우도 다룬다. [wire_mean_lt](../lean/OwfCommit/Binding/SecondPhase/SecondSourceCount.lean#L202-L230)의 원천 상계는 $24+1/2$이다. 유효한 첫 개봉에서 [무거운 잎의 임계식 $\Phi$가 실패](../lean/OwfCommit/Binding/SecondPhase/SecondThresholdEvent.lean#L16-L56)한 부모는 실패한 자식 중 [처음 $v+1$개](../lean/OwfCommit/Binding/SecondPhase/SecondTreeCover.lean#L35-L69)를 고정하므로 $J=1$이다. $\beta=N$이면 루트 실패가 불가능하다. 유효한 개봉은 [원상 검사](../lean/OwfCommit/Binding/SecondPhase/SecondSourceCount.lean#L148-L171)를 통과하며 반대 비트는 [서로 다른 루트 인덱스](../lean/OwfCommit/Binding/SecondPhase/SecondThresholdEvent.lean#L200-L231)를 요구한다. [all_support](../lean/OwfCommit/Binding/SecondPhase/SecondRootCount.lean#L134-L169)는 가능한 출력 전체를 덮는 후보 집합을 센다.

[manuscript_of_count](../lean/OwfCommit/Binding/SecondPhase/SecondRootBudget.lean#L17-L111)는 제곱근의 접선 상계로 옌센 부등식 단계를 계산해 $\varepsilon_{\rm fin}=\min\{1,52q_{\rm root}^4 2^{(6N+1-k-Nk/42)/2}\}$를 얻는다. [native_le_log](../lean/OwfCommit/Binding/SecondPhase/SecondRateAsymptotic.lean#L82-L104)는 실제 폭 $7Nk$에서 $n\ge1680$이면 $2^{-N\log_2 n/210}$ 이하로 명시한다. [public_bound](../lean/OwfCommit/Binding/Reduction/RecordedBindingBound.lean#L140-L159)에는 [첫 개봉 확인 시점의 상계](../lean/OwfCommit/Binding/SecondPhase/SecondAllSupport.lean#L62-L99)를 평균한 항과 첫 단계의 $25/W$가 함께 들어간다. 무거운 원천들이 임계식을 만족할 때의 손실은 별도로 남는다.

<a id="map-4"></a>

## 4. 부분 개봉에서 원상 추출과 결합성

### 첫 개봉에서 무엇을 측정하는가

[원고의 부분 측정 정리](../paper/sections/source.tex#L34-L70)에서 공개 유효성, $z$, $y=\varphi(x)$만 측정하면 같은 결과를 주는 증인들 사이의 결맞음이 남는다. 보조 계산을 되돌리고 $R_\tau$를 적용한 뒤 두 번째 개봉을 읽는다. 두 개봉이 성공하고 라벨이 다를 확률이 $p$이다. 목표와 대화 기록에 독립적인 $\mathrm{Good}(v,y)$는 분석에만 쓴다.

[원고의 증명](../paper/sections/source.tex#L72-L113)은 $q=k$를 직접 처리하고 $q>k$에서 CHV26의 정의 3.1, 구성 4.8과 4.2.4절을 인용한다. 첫 라벨이 목표에 맞으면 즉시 증인을 읽고, 아니면 두 번째 개봉을 계속한다. [CHVReturnedOracle.returned_le](../lean/OwfCommit/Extraction/CHV/ReturnedOracle.lean#L183-L205)는 되감기 뒤 임의의 상태에서 목표별 반환 성공률이 원래 쌍의 성공률 이상임을 보인다.

원고는 모든 해당 실험과 공개 역다항식 $0<\varepsilon\le p$에 공통인 $C_{\rm ext}$로 $\gamma\ge\varepsilon^2/(C_{\rm ext}Mq^2)$를 준다($M=2^k$). Lean은 [CHVPaperEndpoint.widths](../lean/OwfCommit/Extraction/CHV/PaperEndpoint.lean#L30-L39)로 정상 길이에서 $0<k<q$를 보인다. 이 경우에 필요한 CHV 하한도 내부에서 증명한다. [ExtractionBoundEndpoint.conditional_triangle](../lean/OwfCommit/Extraction/SuccessBound/Endpoint.lean#L131-L142)에서 정직한 실행과 각 분기의 측정량을 비교하고 [pure_triangle과 bound](../lean/OwfCommit/Extraction/SuccessBound/Endpoint.lean#L144-L171)는 고정된 성분과 반복 위치의 단일 공개 문맥에 이를 적용한다.

### 지문 오차와 공개 지표의 평균

[원고의 지문 분석](../paper/sections/source.tex#L154-L200)에서 $H$는 출력 질량이 큰 값들의 집합이고 $H_v=\{y\in H:h(y)=a\}$, $v=(h,a)$이다. 반환값 결정 후 새로 고른 지문 $g$에 대해 $g(f_n(x))\in g(H_v)$가 잘못 성립할 확률은 $|H_v|/R$ 이하이다. Lean은 [CHVNativeInversion.output](../lean/OwfCommit/Extraction/CHV/NativeInversion.lean#L80-L97)에서 반환값과 지문 시드의 결합질량을 곱으로 분해한다. $\mathbb E|H_v|\le\Lambda$이므로 평균 오차는 $\Lambda/R$ 이하이다.

[원고](../paper/sections/source.tex#L204-L237)처럼 $Y=f_n(U_n)$에 대해 $(h,h(Y))$를 목표로 준다. [CHVMeasuredTransfer.inversion](../lean/OwfCommit/Extraction/CHV/MeasuredTransfer.lean#L164-L184)의 하한은 지문 통과 점수를 $\Lambda$로 나눈 값에서 $1/R$을 뺀 값이다. 회로는 $H$를 열거하지 않는다.

[원고](../paper/sections/source.tex#L239-L273)는 공통 $q,k$를 갖는 공개 지표의 혼합 실험에 추출을 한 번 적용한다. Lean의 [CHVNativeInversion.lower](../lean/OwfCommit/Extraction/CHV/NativeInversion.lean#L108-L119)는 각 위치 $(c,j)$에서 $p_{cj}>\varepsilon$일 때 추출 하한을 전제로 $G=\varepsilon^2/D-1/R$을 얻는다. 여기서 $D=CMq^2\Lambda$이다. [FixedCHVPooled.lower](../lean/OwfCommit/Extraction/CHV/FixedCHVPooled.lean#L70-L83)는 빈 위치의 성공률을 0으로 놓고 패딩한 평균이 $2\varepsilon$ 이상이며 $G\ge0$이면 전체 성공률을 $\varepsilon G$ 이상으로 보인다. [FixedCHVBudget.calibration](../lean/OwfCommit/Extraction/CHV/FixedCHVBudget.lean#L119-L138)은 위치 선택에 따른 손실까지 포함해 충분히 큰 $n$에서 다항 크기의 $R$과 역다항 성공 하한을 확보한다.

### 두 분기의 은닉성과 첫 적중에서의 결합성

[은닉성 증명](../paper/sections/compiler.tex#L10-L57)에서는 수신자가 고른 분기의 확률을 그대로 둔다. 첫 분기에서 두 비트 실험의 비공개 출력을 각각 이상 분포로 바꾸고, 선택된 각 키에서 새 마스크의 오차를 더한다. 둘째 분기에서는 첫 개봉과 계속 여부까지 모의한다. [TwoPhaseReplay.classicalTranscriptBound](../lean/OwfCommit/Commitment/TwoPhaseReplay.lean#L941-L957)의 합은 $2\varepsilon_1+\varepsilon_{\rm mask}+\varepsilon_2$이다. [PublicHiding.transcriptBound_of_replay](../lean/OwfCommit/Commitment/PublicHiding.lean#L41-L61)가 한 복사본의 $4\varepsilon_h+2^{-g(n)/2}$에 반복 수 $s$를 곱한다.

[원고가 Haitner 등(2009)의 프로토콜 7.2를 인용하는 부분](../paper/sections/compiler.tex#L61-L91)은 분기를 고르는 순서다. 해시값을 받은 뒤 공정하게 분기한다. 첫 분기에서 목록이 적중하거나 둘째 분기에서 빗나간 최초 위치에서 기록만 멈추고 최종 검사까지 계속한다. [OrderedCollision.first와 second](../lean/OwfCommit/Binding/Ordered/OrderedCollision.lean#L34-L60)는 키를 받기 전에 목록의 한 칸을 골라 목표를 내고, 도전 키를 넣어 재개한다. [원고의 충돌 추출](../paper/sections/compiler.tex#L147-L167)에서 목록 원소가 예측한 비트와 관측 비트가 다르면 즉시 읽고, 같으면 반사 뒤 반대 비트의 유효한 개봉을 읽는다. [RecordedCollision.candidate](../lean/OwfCommit/Recording/Coverage/RecordedCollision.lean#L36-L47)는 빈 칸, 중단, 해시 불일치를 배제하고 이 판독을 호출한다.

[원고의 반복 상계](../paper/sections/compiler.tex#L93-L145)에서 미적중 항은 $2^{-s-1}$, 기록으로 인한 추측 손실은 $2\sum_i\zeta_i$이다. [OrderedBound.hit_square와 tail](../lean/OwfCommit/Binding/Ordered/OrderedBound.lean#L46-L80)에서 적중 부분과 나머지를 분리한다. 이때 각 위치에 도달한 확률을 유지해 제곱 부등식을 합친다. 원고는 둘째 분기 기여를 $\sum_i\kappa_i$로 완화한다. [RawSource.physical_bound](../lean/OwfCommit/Extraction/RawSource.lean#L153-L159)는 공개 지표까지 평균한 부호 있는 차이의 상계에서 충돌 확률 $P$와 둘째 분기를 강제한 성공량 $K$를 $\tfrac12\sqrt{\bar s WP+K/2}$로 합친다. 최종 [ProtocolConstructionEndpoint.binding](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L86-L92)은 추출 하한에 복구 오차와 실행 효율성 증명을 결합한다.

<a id="map-5"></a>

## 5. 원천과 루트의 기록, 추정과 복구

결합성 환원은 TCR 키를 받기 전에 비공개 기록을 만든다. 두 단계의 정지 순서와 누락 확률 계산은 원고와 같다. **추정기의 유한 실행 방식과 루트 후보 수 상계**에는 차이가 있다. [ProtocolSecurity.collapse_binding](../lean/OwfCommit/Protocol/ProtocolSecurity.lean#L53-L63)이 쓰는 [ProtocolConstructionEndpoint.binding](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L83-L92)은 기록기의 응답과 평균 실험, 추정·복구 부등식을 함께 쓴다.

### 5.1 기록 뒤에도 같은 효과를 쓰는 이유

[원고의 추측 실험](../paper/sections/continuation.tex#L1-L17)은 두 게임을 공평하게 고르고 거절 시 무작위로 추측한다. 부호 있는 격차가 $d$이면 정답률은 $(1+d)/2$다. Lean은 [guessAtTape_atom](../lean/OwfCommit/Binding/GuessEffect.lean#L188-L199)에서 수신자 난수를 고정하고 두 수락 효과의 차이에 항등연산자를 더해 절반으로 나눈다. [sourceEffect_atom](../lean/OwfCommit/Binding/SourceGuessEffect.lean#L140-L166)은 루트 마스크까지 진행하는 연산을 거꾸로 적용해 원천 시점의 효과를 구하고, 도중에 중단된 확률의 절반도 더한다. [H_recorded](../lean/OwfCommit/Binding/SourceGuessEffect.lean#L243-L266)는 저장 자료를 제외하고 본 실행이 원래 구간과 일치함을 보인다. 따라서 기록으로 바뀐 상태에서도 같은 효과를 평가하며, [rootLoss_guess](../lean/OwfCommit/Binding/GuessEffect.lean#L370-L380)에 따라 추측 손실은 격차에 두 배로 반영된다.

### 5.2 CMSZ 추정과 복구를 구현한 범위

[원고의 추정·복구 보조정리](../paper/sections/source_recording.tex#L22-L72)는 CMSZ22의 추정기와 복구 정리를 인용한다. Lean은 주정리에 필요한 부등식을 직접 증명한다. 세 갈래 보조 상태로 초기 부분공간 위의 효과를 $I/4+P/2$로 만드는 [Layout.compression](../lean/OwfCommit/Recording/HeavySources/SourceEstimate.lean#L452-L464), 연속된 측정 결과가 같은 비율 $u$에서 $2u-1/2$를 읽는 [estimator_unbiased](../lean/OwfCommit/Recording/HeavySources/SourceEstimate.lean#L488-L533)가 이에 해당한다. 값의 범위는 $[-1/2,3/2]$이고 평균은 정확히 $\operatorname{Tr}(P\rho)$다.

Lean은 공개 복구 한도 $L>0$에 대해 $\eta=1/L$, $\delta=\eta^2$로 묶는다. [pairs_add_one](../lean/OwfCommit/Recording/Estimates/UniformEstimateCutoff.lean#L14-L19)에서 채점하는 측정 쌍은 $32L^4$개다. [repeat_tail](../lean/OwfCommit/Recording/Concentration/Repeat.lean#L33-L57)은 첫 측정 뒤의 상태에서 다시 추정한 결합분포를 고유값별로 비교한다. 두 추정의 집중 상계와 복귀 실패항 $(5/8)^{32L^4}$을 [total](../lean/OwfCommit/Recording/Estimates/UniformEstimateCutoff.lean#L67-L75)에서 $\delta$ 안에 넣는다. 초기 부분공간 밖에 남은 질량은 [StateRecoveryChannel.apply](../lean/OwfCommit/Simulation/StateRecovery/Channel.lean#L96-L107)에 따라 최대 혼합 상태로 돌린다. 이때도 추정 평균은 유지된다.

복구에서는 저장한 추정값의 허용 구간과 관측한 결과의 사영을 번갈아 검사한다. [tail_bound](../lean/OwfCommit/Recording/RepairBounds/Cutoff.lean#L84-L88)는 한도에 남은 질량을 입력 자취의 $1/L$ 이하로 제한한다. [repair](../lean/OwfCommit/Recording/Estimates/UniformEstimateRepair.lean#L134-L145)는 한도에서도 상태를 반환한다. [RepairBoundEndpoint.estimates](../lean/OwfCommit/Recording/RepairBounds/Endpoint.lean#L39-L61)는 이를 합쳐 [원고와 같은 비용식](../lean/OwfCommit/Binding/Reduction/PublicRepairSchedule.lean#L18-L27)을 충족한다. 결과 수가 $K$이면 $b_K=K(\delta+1/L)+4\sqrt\delta$, 한 주기의 손실은 $2\eta+2b_K$, 마지막 추정은 $\eta+2\delta$ 이하다.

### 5.3 원천의 기록과 두 시점의 결합

[원천 절차](../paper/sections/source_recording.tex#L91-L128)는 매 시행에서 추정 직후 멈출 수 있다. 균등하게 고른 정지 위치에 앞선 최대 $T-1$회만 측정과 복구를 끝낸다. 원천 위치와 지문 시드를 고정하면 결과는 $(z,g(f_n(x)))$ 또는 실패이므로 [sourceBins](../lean/OwfCommit/Binding/Reduction/PublicRepairSchedule.lean#L173-L178)의 크기는 $MR+1$이다. [first_eq_capture](../lean/OwfCommit/Recording/Coverage/LoggedCandidates.lean#L14-L43)는 지문이 해당 무거운 값들의 지문 집합에 들어가는 첫 기록을 읽는다. 충돌로 가벼운 값도 통과할 수 있다. 판정은 분석에만 쓰며 원천별 [후보 수는 최대 하나](../lean/OwfCommit/Recording/Coverage/LoggedCandidates.lean#L65-L74)다.

[원고의 쌍 계산](../paper/sections/source_recording.tex#L214-L249)처럼 첫 양성 기록과 이후의 다른 양성 출력을 짝짓는다. [pairCoupling](../lean/OwfCommit/Recording/SourceRecordCounting.lean#L133-L152)은 두 위치의 원천을 같게 강제한 실험의 성공률 $p_{\rm pair}$에 대해 $\mathbb E D_{\rm pair}=T^2p_{\rm pair}/\bar r$를 보인다. [heavyMiss_le](../lean/OwfCommit/Recording/HeavySources/Readout.lean#L147-L175)는 이 계산을 실제 측정과 중단 전의 도달 확률에 적용해 $q_{\rm leaf}\le\bar r r/T+T p_{\rm pair}$를 얻는다.

### 5.4 루트를 미리 실행하는 이유와 목록 비용

복구가 이후의 개봉을 바꿀 수 있어 [원고의 준비 회로](../paper/sections/source_recording.tex#L320-L354)는 내부 노드와 마스크를 모의한 뒤 균등하게 고른 횟수만큼 루트 시행과 복구를 실행한다. [tagAt_checked](../lean/OwfCommit/Recording/HeavySources/SourceContinuation.lean#L222-L235)는 성공한 반사 보고에서 각 원천의 첫 인덱스와 역상을 같은 공개 기록에 연결한다. [outside_eq](../lean/OwfCommit/Recording/Roots/LookaheadWitness.lean#L97-L109)는 그 보고의 문자열이 후보 밖에 있을 확률과 가상 루트 시행의 균등 평균 $\bar\mu$가 같음을 보인다. [missCharge_le](../lean/OwfCommit/Binding/Reduction/RecordedBindingBound.lean#L99-L106)에서 무거운 원천의 누락에 두 번째 단계의 임계식 실패 $\varepsilon_{\rm fin}$을 더한다.

[원고의 루트 정리](../paper/sections/parent_recording.tex#L94-L173)는 Dupuis 등의 추정·기록·복구 순서를 쓴다. Lean도 [uniform_stop_fresh_le](../lean/OwfCommit/Recording/RecordingCoverage.lean#L78-L99)에서 목록에 처음 나오는 후보만 세고, [grouped_loss](../lean/OwfCommit/Recording/GroupedRepair.lean#L127-L188)에서 각 후보와 실패를 따로 두고 나머지를 묶는다. 분리한 결과의 복구 뒤 상태가 같아 실제 측정의 추가 손실은 후보 밖 확률로 제한된다. [원고](../paper/sections/parent_recording.tex#L34-L54)의 $B_0=32$ 자리에 Lean은 [candidateMean_le](../lean/OwfCommit/Recording/Coverage/RecordedRootMean.lean#L60-L77)로 **기댓값 상계 25**를 쓰고 [root_le](../lean/OwfCommit/Binding/Reduction/PublicRepairSchedule.lean#L215-L254)에서 결과 수에 대한 일차식을 평균해 $25+2=27$을 쓴다. 개별 목록의 길이 한도는 여전히 $W-1$이다. [public_bound](../lean/OwfCommit/Recording/HeavySources/BindingBound.lean#L50-L90)는 $\bar\mu$를 위 상계로 대체해 목록 누락에 $25/W$를 더하고, 복구 손실에는 그 상계의 $W$배를 더한다.

<a id="map-6"></a>

## 6. XOR 공유에서 비트 커밋먼트 정리까지

### 같은 항등식으로 전체 격차를 한 몫으로 옮긴다

[원고의 XOR 보조정리](../paper/sections/assembly.tex#L9-L41)는 전체 검증을 통과한 **비정규화** 상태에서 출발한다. 앞의 $j$개 몫에 위상을 걸어 얻은 상태를 $\rho_j$라 하면, 패리티 측정으로 생기는 차이는 다음 합이다.

$$
\rho_0-\mathcal E_{\rm par}(\rho_0)
=\frac{\rho_0-\rho_G}{2}
=\sum_{j=1}^G\bigl(\rho_{j-1}-\mathcal E_j(\rho_{j-1})\bigr).
$$

Lean의 [`parity_dephasing_telescope`와 `signed_gap_telescope`](../lean/OwfCommit/Commitment/XorHybrid.lean#L37-L68)는 행렬 등식과 판정 효과를 적용한 등식을 분리한다. [`point_sum`](../lean/OwfCommit/Binding/Reduction/OriginalGap.lean#L28-L66)과 [`ordinary_sum`](../lean/OwfCommit/Binding/Reduction/OriginalGap.lean#L100-L119)이 각 고전 경로에서 시작해 원래 실험의 가중치를 유지하며 합친다. [`whole_gap`](../lean/OwfCommit/Binding/Ordered/OrderedPublic.lean#L239-L253)은 패딩까지 포함한 무작위 선택에서 $\bar G$를 곱하면 원래의 부호 있는 격차가 나온다고 증명한다. 실패 경로에는 점수 0이 남는다. 이 단계는 원고의 환원과 같다.

### 반복 횟수와 오차는 다르게 정한다

대표적인 차이가 [원고의 반복 횟수 선택](../paper/sections/assembly.tex#L43-L86)이다. 원고는 무한히 많은 길이에서 양의 역다항 격차가 남는 방향을 골라 $d_0=n^{-c}/\bar G$, $\xi=(d_0/\bar s)^2$로 두고, [혼합 기록 오차](../paper/sections/assembly.tex#L88-L126)가 $o(\xi)$임을 보인다. Lean의 [`collapseBinding`](../lean/OwfCommit/Binding/NativePreparedCommitment.lean#L41-L106)은 임의의 지수 $k$를 먼저 잡고 두 부호에 대해 각각 충분히 큰 모든 길이에서 격차를 $(n+1)^{-k}$보다 작게 만든다. 두 결론을 동시에 적용해 절댓값을 제어한다.

아래에서 $P(x)=2^{\lceil\log_2 x\rceil}$이고 막대 표시는 해당 수를 2의 거듭제곱으로 올린 값이다. Lean 쪽은 $\delta=(n+1)^{-k}/\bar G$, $Z=\delta^{-2}$로 쓴다. 기호 $r$은 한 복사본에서 원천의 수를 뜻한다. [Lean의 선언과 실제 식](../lean/OwfCommit/Binding/Reduction/PublicModelSchedule.lean#L24-L52)에서 `publicCount`와 `repetitions`는 이미 [패딩된 수](../lean/OwfCommit/Binding/Ordered/OrderedPublic.lean#L19-L24)다.

| 수량 | 원고에서의 선택 | Lean에서의 선택 |
| --- | --- | --- |
| 루트 반복 $W$ | $P((n+1)(32+1)/b)$ | $P(200\bar s Z+1)$ |
| 원천 반복 $T$ | $P((n+1)W\bar r r/b)$ | $P(64(W+1)\bar s\bar r r Z+1)$ |
| 복구 정밀도의 분모 | $P((n+1)(J+1)(K+1)/b)$ | $128\bar G s(T+W+1)(K_{\rm src}+32)(n+1)^k$ |

마지막 행의 $J,K$는 원고의 공통 반복·결과 수 상계다. Lean의 $K_{\rm src}$는 [원천의 구간 수 `sourceBins`와 `nativeCutoff`](../lean/OwfCommit/Binding/Reduction/PublicRepairSchedule.lean#L153-L178)로 정의한다. 양쪽 모두 분모 $N$에서 $\eta=1/N$과 $\delta_{\rm est}=1/N^2$을 쓴다. [Lean의 복구 비용 계산](../lean/OwfCommit/Binding/Reduction/PublicRepairSchedule.lean#L18-L90)에서 쓰는 오차 변수와 위의 격차 하한 $\delta$는 서로 다른 값이다.

[최종 유한 부등식](../lean/OwfCommit/Binding/Reduction/PublicModel.lean#L282-L317)은 [원고의 마지막 식](../paper/sections/assembly.tex#L144-L159)과 같이 반복의 꼬리, 충돌과 누락의 제곱근 항, 복구 손실의 합으로 격차를 제한한다. 세부 수치는 [`allocated_budget`](../lean/OwfCommit/Binding/Reduction/PublicModelAsymptotic.lean#L83-L103)에서 직접 확인할 수 있다. 꼬리는 $\delta/8$, 충돌 항은 $\delta^2/2$, 루트 목록 항은 $\delta^2/8$, 표본·쌍·두 번째 단계의 세 항은 각각 $\delta^2/(64(W+1))$, 기본 복구 손실은 $\delta/16$ 이하로 둔다. [`slots_budget`과 `sampling_budget`](../lean/OwfCommit/Binding/Reduction/PublicModelSchedule.lean#L57-L91)은 위의 $W,T$를 이 계산에 대입한다. 따라서 최종 모순의 원리는 같지만 원고의 매개변수 식 자체를 그대로 검증했다는 해석은 피해야 한다.

### 중간 가정은 어디서 채워지는가

[`ProtocolConstructionEndpoint.binding`](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L68-L92)은 충돌 실험의 응답과 선택한 혼합 실험의 구현을 입력으로 받는다. [`ProtocolSecurity.collapse_binding`](../lean/OwfCommit/Protocol/ProtocolSecurity.lean#L48-L66)은 실제 회로로 이 조건들을 채우고 [`FixedExecution.collapse_binding`](../lean/OwfCommit/Model/FixedExecution.lean#L31-L52)은 잘못된 교환이 있으면 마지막에 반드시 거절하는 실행으로 옮긴다. [유한 제어 모형의 주정리](../lean/OwfCommit/Theorems.lean#L115-L133)의 외부 전제에는 이 중간 조건들이 남지 않는다.

<a id="map-7"></a>

## 7. NP 논증의 건전성과 영지식

[원고의 NP 정리](../paper/sections/introduction.tex#L65-L91)와 Lean은 **건전성에는 한 간선의 개봉 실험을, 영지식에는 도전 추측과 두 번의 위상 이동을 쓴다.** 유한 제어 모형의 [`Theorems.commitments_and_zk`](../lean/OwfCommit/Theorems.lean#L119-L133)에서 [`ProtocolConstructionEndpoint.argument`](../lean/OwfCommit/Protocol/Construction/Endpoint.lean#L107-L126)까지 따라가면, 비트 커밋먼트의 결합성(collapse-binding)으로 건전성을, 통계적 은닉성으로 시뮬레이션의 정확도를 보인다. [원고](../paper/sections/zero_knowledge.tex#L4-L15)와 마찬가지로 문자열 보안 정리 전체를 전제하지 않는다. [회로 모형의 주정리 `CircuitTheorems.commitments_and_zk`](../lean/OwfCommit/CircuitTheorems.lean#L192-L251)는 검증자가 지운 메시지까지 별도 공개 기록으로 남겨 최종 보유 상태 및 참조계와 함께 다항 시간에 모의하는 결론을 포함한다.

### 프로토콜과 증인 보존 환원

[원고의 프로토콜](../paper/sections/zero_knowledge.tex#L17-L49)에서 증명자는 그래프의 $h$개 정점을 순열 $\pi$로 재명명하고 인접 행렬 $A$의 대각선 위 $m=\binom h2$개 항목을 [사전순](../lean/OwfCommit/Arguments/Graph/HamiltonianProtocol.lean#L92-L96)으로 하나씩 커밋한다. [`HamiltonianProtocol.check`](../lean/OwfCommit/Arguments/Graph/HamiltonianProtocol.lean#L279-L308)는 도전 0에서 $\pi$와 모든 개봉을, 도전 1에서 해밀턴 순환과 그 간선들이 모두 1이라는 개봉을 검사한다. 형식이나 도전이 맞지 않으면 거절한다. [`GraphWire.encode`](../lean/OwfCommit/Arguments/Graph/GraphWire.lean#L217-L221)는 사전순으로 각 무향 간선의 순환 포함 여부를 표시하고 포함된 간선에 개봉 증거를 붙인다. 같은 비트에 대한 개봉 증거는 여러 개여도 된다.

Lean에서는 [`MachineNP.circuits_of_machine`](../lean/OwfCommit/Arguments/Reduction/MachineNPEquivalence.lean#L39-L69)이 다항 시간 판정 기계를 균일한 검증 회로로 바꾼다. [`CircuitNP.formula`](../lean/OwfCommit/Arguments/Reduction/NPFormula.lean#L9-L24)로 회로를 논리곱 표준형으로 나타낸 뒤, [`CircuitNP.witness_preserving_reduction`](../lean/OwfCommit/Arguments/Reduction/NPReduction.lean#L25-L73)은 문장에서 유향 그래프를, 문장과 증인에서 그 그래프의 순환 순서를 계산하는 두 기계를 만든다. [`DirectedHamiltonian.expand`](../lean/OwfCommit/Arguments/Graph/DirectedHamiltonian.lean#L88-L110)는 정점 하나를 세 정점의 경로로 바꾼다. 주어진 증인으로 무향 해밀턴 순환을 만들 수 있고, [역방향](../lean/OwfCommit/Arguments/Graph/DirectedHamiltonian.lean#L320-L325)으로는 그런 순환이 있으면 원래 증인이 존재함을 보인다. [`MeasuredArgument.argumentFromCommitment`](../lean/OwfCommit/Protocol/MeasuredArgument.lean#L56-L92)는 비트 커밋먼트의 완전한 정확성으로부터 정직한 증명자가 참인 입력에서 확률 1로 수락됨을 보이고, 정직한 실행과 시뮬레이터의 다항 시간도 보장한다.

### 단일 도전과 반복의 건전성

[원고의 단일 도전 증명](../paper/sections/zero_knowledge.tex#L95-L120)은 해밀턴 순환이 없는 그래프와 증명자 상태의 공동 생성과 뒤이은 상호작용을 함께 평균한다. Lean에서 [`NPGenerator.Generator.joint_law`](../lean/OwfCommit/Arguments/Provers/Generator.lean#L31-L68)는 양의 확률을 갖는 모든 생성 경로에서 문장이 거짓이라는 조건 아래 그 문장과 **같은 경로의 조건부 증명자 상태**가 원래 생성기의 결합 분포를 따름을 보인다. 증인 보존 환원을 통해 이 문장은 해밀턴 순환이 없는 그래프로 옮겨진다.

[도전을 $i$로 고정한 실험](../lean/OwfCommit/Arguments/Graph/GraphInteraction.lean#L42-L61)에서 도전 전의 중단도 거절로 세어 수락확률을 $p_i$라 하고 $p=(p_0+p_1)/2$라 하자. 응답을 구현하는 유니터리 $U_i$와 수락 사영 $D_i$에 대해 $P_i=U_i^\dagger D_iU_i$라 두면, [`ChallengeSoundness.Tests.excess_sq_le_joint`](../lean/OwfCommit/Arguments/Soundness/ChallengeSoundness.lean#L22-L60)는 직교분해와 삼각부등식으로 다음을 얻는다.

$$
 (p-\tfrac12)_+^2\le q_0=\|P_1P_0\psi\|^2 .
$$

여기서 $\psi$는 커밋 직후의 상태를 정화한 벡터이고 $q_0$는 도전 0을 통과하고 응답을 되돌린 뒤 도전 1도 통과할 확률이다. [원고의 측정 실험](../paper/sections/zero_knowledge.tex#L122-L154)에서 $q_j$는 도전 0 통과 뒤 앞의 $\min(j,m)$개 비트만 측정하고 같은 절차를 밟을 때의 결합 통과확률이다. 순열과 개봉 증거는 측정하지 않는다. Lean은 [`NPGenerator.slots`](../lean/OwfCommit/Arguments/Provers/Generator.lean#L105-L145)에서 생성기별 정점 수 상계의 제곱을 덮는 2의 거듭제곱 $M$을 택한다. 커밋 전에 $M$개 중 한 자리 $e$를 균일하게 뽑고, 행렬의 범위를 벗어난 $e>m$이나 도전 0을 통과하지 못한 경우의 기여는 0으로 둔다.

* 확률 $1/4$의 분기에서는 $e$에 앞선 항목만 측정한다. 선택한 비트의 미측정과 측정에 따른 수락확률 차이는 $q_{e-1}-q_e$이고, 평균은 $(q_0-q_M)/M$이다.
* 확률 $3/4$의 분기에서는 행렬 전체를 기록하고 $A_e=0$일 때만 전이를 검사한다. 해밀턴 순환이 없는 그래프에서 수락되는 순환 응답은 기록된 0을 적어도 한 자리에서 1로 열어야 한다. 따라서 선택한 자리의 전이 확률 질량은 평균 $q_M/M$ 이상이다. [원고의 제어 큐비트 검사](../paper/sections/zero_knowledge.tex#L70-L93)와 [`ChallengeSoundness.controlPlus_gap`](../lean/OwfCommit/Arguments/Soundness/ChallengeSoundness.lean#L62-L83)에서 제어 큐비트를 $X$ 기저로 측정해 $+$를 얻는 확률의 차이는 이 질량의 절반이다.

[`NativeWireSoundness.Edges.experiment`](../lean/OwfCommit/Arguments/Soundness/NativeWireSoundness.lean#L53-L77)에서 두 분기를 합친 차이 $d$는 **미측정 수락확률에서 측정 수락확률을 뺀 값**이다. [`OpeningAdvantage.joint_le_signed`](../lean/OwfCommit/Opening/OpeningAdvantage.lean#L25-L33)에서 쓰는 부호와 상수도 원고와 같다.

$$
 d\ge\frac{q_0-q_M}{4M}+\frac{3q_M}{8M},\qquad q_0\le 4Md .
$$

원고는 [순환 응답의 개봉 레지스터를 맞바꾸는 방식](../paper/sections/zero_knowledge.tex#L139-L154)으로 이 전이를 설명한다. Lean의 [`NPResponseRegisters.route`](../lean/OwfCommit/Arguments/Provers/ResponseRegisters.lean#L294-L305)는 전체 응답과 순환 응답이 같은 기저의 서로 다른 영역에 있는 점을 이용해 두 좌표 순열을 항등으로 두고, [어느 비트와 증거를 읽을지](../lean/OwfCommit/Arguments/Provers/ResponseRegisters.lean#L258-L266) 지정한다. [`TerminalCircuitClose.realize`와 `TerminalCircuitClose.gap`](../lean/OwfCommit/Opening/TerminalCircuit/Close.lean#L147-L184)은 마지막 회로가 측정 전후의 국소 수락확률을 각각 보존함을 보인다. [`NPStreamReduction.canonical_eq`](../lean/OwfCommit/Arguments/Provers/StreamReduction.lean#L55-L72)는 기록과 간선 선택에 대해 평균한 차이를 원래 실험의 차이와 연결한다.

[원고](../paper/sections/zero_knowledge.tex#L149-L158)는 이 송신자에 결합성을 바로 적용한다. Lean의 [`OpeningAdvantage.FrequentlyTransfers.sound`](../lean/OwfCommit/Opening/OpeningAdvantage.lean#L115-L141)에 필요한 [전달 조건](../lean/OwfCommit/Opening/OpeningAdvantage.lean#L94-L99)은 더 약하다. $d$가 무한히 많은 길이에서 역다항 이상이면, 그중 무한히 많은 길이에서 한 고정 송신자가 역다항 이상의 차이를 내도록 구성하면 충분하다. 이는 결합성에 모순되므로 $p\le 1/2+\mathrm{negl}(n)$이다.

[순차 반복 증명](../paper/sections/zero_knowledge.tex#L258-L276)에서는 $k$회부터 거꾸로 동전을 던져 처음 앞면이 나온 회차 $j$를 확률 $2^{j-k-1}$로 선택한다. [`NPOnlineSchedule.pick_tape`](../lean/OwfCommit/Arguments/Provers/OnlineSchedule.lean#L28-L60)는 미리 뽑은 $k$비트로 같은 선택을 구현한다. 같은 그래프와 증명자 상태에서 처음 $j-1$개 라운드를 한 번씩 실행하고, 모두 통과하면 실제 검증자와 $j$번째 라운드를 진행한다. 앞선 라운드 중 하나라도 실패하거나 동전이 전부 뒷면이면 성공률 $1/2$인 대체 전략을 쓴다. 이렇게 얻은 단일 도전 수락확률을 $p^\star$, 처음 $j$개 라운드를 모두 통과할 확률을 $s_j$라 두고 $s_0=1$로 놓는다. [`SequentialSoundness.PrefixExperiment.selectedAcceptance_gap`](../lean/OwfCommit/Arguments/Soundness/SequentialSoundness.lean#L82-L109)은 아래 등식의 양 끝이 같음을 귀납으로 증명한다.

$$
 p^\star-\tfrac12
 =\sum_{j=1}^k 2^{j-k-1}\bigl(s_j-\tfrac12 s_{j-1}\bigr)
 =\tfrac12(s_k-2^{-k}).
$$

[`NPStreamWire.selected_law`](../lean/OwfCommit/Arguments/Provers/StreamWire.lean#L105-L117)에서 개봉 차이를 계산할 때에는 대체 전략의 기여가 0이므로 중단과 함께 거절로 처리한다. 원고는 다항 시간에 계산 가능한 다항 유계 $k$에 대해 $s_k\le 2^{-k}+\mathrm{negl}(n)$을 얻는다. Lean의 [`NativeWireSoundness.repeated_of_oneRound`](../lean/OwfCommit/Arguments/Soundness/NativeWireSoundness.lean#L105-L128)는 원고의 최종 선택인 [`SequentialSoundness.logSquaredRounds`](../lean/OwfCommit/Arguments/Soundness/SequentialSoundness.lean#L159-L169), 즉 $k=\max\{1,\lceil\log_2 n\rceil^2\}$에 적용해 수락확률이 무시 가능함을 보인다.

### 영지식의 일치 분기와 두 위상 이동

[원고](../paper/sections/zero_knowledge.tex#L168-L207)와 Lean 모두 도전을 공정한 비트 $g$로 추측한다. $g=0$이면 재명명한 그래프에, $g=1$이면 고정한 순환을 무작위로 재명명한 행렬에 커밋한다. 시뮬레이터는 증인을 쓰지 않는다. 균일 순열을 쓰고 두 추측에서 모두 실제 그래프를 재명명하는 비교 실험에서는 일치 여부를 검사하기 전까지 추측과 검증자의 상태가 독립이다. 따라서 이 비교 실험에서 일치한 분기에서 증인으로 정직하게 응답하고 그 분기의 정규화 전 출력에 2를 곱하면 실제 상태를 얻는다.

[`MatrixGuess.Game.matrixHybrids`](../lean/OwfCommit/Simulation/MatrixGuess.lean#L186-L222)는 균일 순열 아래 증인 순환의 상과 증인 없이 뽑은 순환의 분포를 맞춘다. 순환 위의 간선은 두 행렬에서 모두 1이므로 그 세션의 난수는 그대로 두고 순환 밖의 세션만 하나씩 바꾼다. 이렇게 하면 적응적 검증자와의 대화 및 순환의 간선을 열 때 필요한 증거를 함께 비교할 수 있다. [원고의 제한된 순열 표본화](../paper/sections/zero_knowledge.tex#L32-L39)와 [`PermutationDecoder.fromBits_law`](../lean/OwfCommit/Arguments/Permutations/PermutationDecoder.lean#L44-L56)는 $\lceil\log_2(h!)\rceil$비트씩 최대 $n$회 뽑고 모두 실패하면 항등순열을 쓴다. 각 실험의 분포 변화는 $2^{-n}$ 이하이고 완전성은 유지된다.

[원고](../paper/sections/zero_knowledge.tex#L209-L236)와 [`AdaptiveVerifierTree.closeRound`](../lean/OwfCommit/Circuits/AdaptiveControl/AdaptiveVerifierTree.lean#L136-L151)는 **일치 여부를 보존하면서 응답 처리까지 순방향 연산에 포함한다.** [중단하거나 도전이 누락된 경우](../lean/OwfCommit/Simulation/VerifiedSimulation.lean#L342-L358)에는 추측이 0일 때만 일치로 처리하고, 두 추측 모두 검증자의 실제 중단 상태를 유지한다. 그 밖의 불일치에는 고정된 출력을 쓴다. [`RoundSchedule.matched`](../lean/OwfCommit/Simulation/RoundSchedule/Schedule.lean#L40-L49)는 임의의 참조계를 포함한 입력에서 일치 분기의 작용을 난수별 실행의 평균으로 나타낸다. 순방향 등거리사상을 $J$, 일치 사영을 $P$, $S_Q=I+(i-1)Q$라 두면 [`QuantumRewinding.oneRewind_apply`](../lean/OwfCommit/Simulation/QuantumRewinding.lean#L125-L150)는 원고와 같은 항등식을 준다.

$$
 S_{JJ^\dagger}S_PJ=(i-1)PJ+iJ(I-2J^\dagger PJ).
$$

[`PhysicalWorkspace.Program.rewind`](../lean/OwfCommit/Simulation/PhysicalWorkspace.lean#L103-L135)는 순방향 연산, 일치 위상 이동, 역방향 연산, 작업 레지스터가 모두 0인 부분공간의 위상 이동, 순방향 연산 순으로 게이트를 적용하면 초기화된 부분공간에서 이 식이 구현됨을 보인다. 보조 입력은 0으로 제한하지 않는다.

### 추적 거리의 상계와 별도 공개 기록

[원고](../paper/sections/zero_knowledge.tex#L238-L256)는 한 회의 오차를 $O(\delta)$, $k$회 누적 오차를 $O(k\delta)$로 쓴다. 비트 하나의 은닉 오차를 $\epsilon$이라 하면 [일치 분기 보조정리](../paper/sections/zero_knowledge.tex#L168-L177)에서 $\delta=m\epsilon+\mathrm{negl}(n)$이다. Lean에서 [순열 표본화 항](../lean/OwfCommit/Simulation/MatrixGuess.lean#L245-L255)을 포함해 $D=m\epsilon+2\cdot2^{-n}$이라 쓰면 [`MeasuredRewindError.native_balance`](../lean/OwfCommit/Simulation/MeasuredRewindError.lean#L68-L91)에 따라 일치확률과 $1/2$ 사이의 거리는 $D/2$ 이하이다. [`SimulationBounds.Round.bound`와 `SimulationBounds.Rounds.distance_le`](../lean/OwfCommit/Simulation/SimulationBounds.lean#L59-L96)는 일치 분기의 정규화 전 출력을 두 배로 한 값을 중간에 둔다. 이 값과 되감기 출력의 차이는 각 검사에서 $6D$ 이하이고, 이 값과 실제 상태의 차이는 $D$ 이하이다. 남은 상호작용에 따른 추적 거리의 수축성을 써서 이상적 시뮬레이터의 $k$회 추적 거리를 $7kD$로 상계한다.

정점 수가 $C(n+1)^\ell$ 이하인 그래프에 공통으로 쓸 수 있도록 [`GraphSimulation.Simulation.toRealization`](../lean/OwfCommit/Simulation/GraphSimulation.lean#L113-L129)은 $m$을 $B=(C(n+1)^\ell)^2$로 대체한다. $D_B=B\epsilon+2\cdot2^{-n}$이라 두면 [정직한 순열 표본화](../lean/OwfCommit/Simulation/SampledHonest.lean#L141-L165)와 [`MeasuredBranchSimulator.guarantee`의 회로 비교](../lean/OwfCommit/Simulation/MeasuredBranchSimulator.lean#L73-L113)까지 [`SZKApproximateRepeats.compiled_secure`](../lean/OwfCommit/Simulation/Implementation/ApproximateRepeats.lean#L150-L187)에서 합쳐 얻는 상계는 다음과 같다.

$$
 7kD_B+k2^{-n}+8k(D_B+2^{1-n}).
$$

가운데 항은 정직한 증명자의 표본화에서 온다. 원고도 [일치 분기를 두 배로 할 때와 정직한 실험의 표본화 오차](../paper/sections/zero_knowledge.tex#L202-L206)를 각각 $2^{1-n}$과 $2^{-n}$으로 구분한다. 마지막 괄호의 $2^{1-n}$은 [`RejectedRoundLink.accurate`](../lean/OwfCommit/Simulation/RejectedRounds/Link.lean#L41-L56)의 열 연산자 오차 상계 $2^{-n}$을 [`MatchedColumnSimulator.measured_of_columns`](../lean/OwfCommit/Simulation/MatchedColumnSimulator.lean#L37-L45)에서 검사 확률 차이로 바꾼 상계다. 이는 증명에서 허용한 여유다. 일치 분기의 작용이 임의의 결합 입력에서 정확히 같다는 [`CoherentSimulationCore.exactBranch`](../lean/OwfCommit/Simulation/Coherent/Core.lean#L103-L107)도 있지만, 주정리는 [`CoherentSimulationCore.measured`](../lean/OwfCommit/Simulation/Coherent/Core.lean#L74-L78)를 거쳐 위 상계를 쓴다.

[`Theorems.np_argument_with_readouts`](../lean/OwfCommit/Theorems.lean#L67-L71)는 검증자가 보관한 메시지를 포함해 최종 보유 상태에서 읽을 수 있는 정보를 참조계와 함께 다룬다. [원고의 별도 공개 기록](../paper/sections/zero_knowledge.tex#L247-L256)은 검증자가 지운 메시지도 담는다. Lean의 [`TranscriptBridge.Event`와 `TranscriptBridge.watch`](../lean/OwfCommit/Transcripts/Simulation/Wire.lean#L21-L52)는 간선별 커밋 대화, 유효한 도전 비트, 실제로 전달된 응답, 중단을 기록한다. 커밋 도중의 중단에는 도전 기록이 없다. 커밋을 모두 마친 뒤 도전이 없거나 잘못되면 ‘도전 없음’과 중단을 차례로 기록한다. 기록은 검증자의 결정에 쓰이지 않는다. [`TranscriptBridge.full_marginal`](../lean/OwfCommit/Transcripts/Simulation/Full.lean#L98-L104)에 따라 기록을 버리면 보유 상태와 참조계의 원래 결합 상태가 정확히 복원된다.

회로 주정리의 [`CircuitTheorems.Argument.simulation`](../lean/OwfCommit/CircuitTheorems.lean#L67-L85)은 검증자마다 증인 없이 작동하는 시뮬레이터 하나를 고른다. [`PrintedCircuit.Static.Close`](../lean/OwfCommit/Circuits/Printing/View.lean#L79-L119)에서는 문장 길이의 다항 상계마다 하나의 무시 가능한 오차가 그 안의 모든 참 문장, 증인, 보조 입력과 참조계의 결합 상태에 공통으로 적용된다. 같은 모의 출력에서 [전체 기록](../lean/OwfCommit/Circuits/PrivateRegisters/Secure.lean#L72-L95)이나 기록에서 계산한 임의의 유한값 통계량을 읽어도 보유 상태와 참조계를 함께 비교할 수 있다. [`PrintedCircuit.Static.Machine.Timetable`](../lean/OwfCommit/Circuits/Printing/Clock.lean#L37-L74)은 회로 생성, 게이트 실행과 기록의 고전적 판독까지 포함한 최악 실행 시간이 다항식으로 제한됨을 보인다. [`PrintedCircuit.Complete`](../lean/OwfCommit/Circuits/Printing/Complete.lean#L54-L64)에서 회로와 판독기는 정해진 모의 채널을 정확히 구현한다. 이 채널의 출력과 실제 실행의 결합 상태 사이에는 무시 가능한 추적 거리 상계가 적용된다.

<a id="map-8"></a>

## 8. 다항 길이 문자열과 외부 길이 입력

[원고의 따름정리](../paper/sections/assembly.tex#L161-L169)와 [서론의 문자열 보장](../paper/sections/introduction.tex#L50-L53)는 두 경우를 모두 다룬다. 보안 매개변수 $1^n$에서 공개 길이 $1^m$을 계산할 수도 있고, 첫 메시지를 보내기 전에 $1^m$을 입력으로 받을 수도 있다. 두 경우 모두 $m=m(n)$은 다항식으로 상계된다. **원고와 Lean은 모두 외부 길이에 대한 결합성을 증명한다.** 원고는 공개 입력이 곧 길이인 경우를 직접 증명하고, Lean은 첫 입력과 실제 실행 횟수가 서로 다른 경우까지 다룬다.

### 공통 증명과 길이를 계산할 수 있는 경우

[은닉성 증명](../paper/sections/assembly.tex#L170-L176)에서는 각 위치에 독립적인 난수를 쓰고 같은 길이의 두 문자열을 한 비트씩 바꾼다. 수신자가 앞선 대화 기록을 보관하고 그 양자 상태가 참조계와 얽혀 있어도 한 번의 교체가 추적 거리에 미치는 영향은 비트 은닉 오차 $\varepsilon(n)$ 이하이다. 이후의 상호작용은 추적 거리를 늘리지 않으므로 [`StringHiding.distance_le`](../lean/OwfCommit/Strings/Hiding.lean#L218-L249)의 상계는 $m\varepsilon(n)$이다. [`StringOpening.perfect`](../lean/OwfCommit/Strings/Opening.lean#L17-L29)는 비트별 완전 정확성에서 문자열 전체의 완전 정확성을 얻는다.

[결합성 증명](../paper/sections/assembly.tex#L178-L185)에서는 모든 길이에 같은 균일 송신자와 판별자를 쓴다. 모든 개봉을 먼저 검증하고 앞에서부터 메시지 비트만 하나씩 측정한다. 증인은 측정하지 않으므로 같은 비트를 여는 증인 사이의 중첩은 유지된다. 앞의 $i-1$개 비트를 이미 측정했을 때, $i$번째 비트의 측정 전 판별자의 수락 확률에서 측정 후 수락 확률을 뺀 값을 $d_{\ell,i}$라 하자. 검증에 실패한 경우는 양쪽 모두 0으로 센다.

길이 $\ell$의 전체 격차는 $d_\ell=\sum_{i=1}^{\ell}d_{\ell,i}$이다. [`StringOpening.Test`](../lean/OwfCommit/Strings/Opening.lean#L30-L68)의 [`StringOpening.Test.matrix_sum`과 `StringOpening.Test.sum_selected`](../lean/OwfCommit/Strings/Opening.lean#L206-L236)는 중간 항이 소거되는 이 항등식을 상태와 수락 확률에 대해 각각 증명한다. 패딩 위치의 기여와 빈 문자열의 격차는 0이다. 6절의 XOR 위상 합과는 다른 항등식이다.

[`StringCommitment.Generated`](../lean/OwfCommit/Strings/Model.lean#L38-L49)는 하나의 프로그램이 다항 시간에 $1^n$으로부터 $1^m$을 계산한다는 조건이다. [`Theorems.polynomial_length_commitment`](../lean/OwfCommit/Theorems.lean#L59-L65)는 자연수 계수 다항식에서 이 생성기를 얻는다. [원고의 직접 환원](../paper/sections/assembly.tex#L187-L193)은 커밋 전에 한 위치를 균일하게 뽑아 그곳에서 실제 수신자와 상호작용하고 나머지 위치는 직접 모의 실행한다.

원고는 다항 상계 $m_{\max}=m_{\max}(n)\ge m$에 대해 $M_{\rm len}=2^{\lceil\log_2(m_{\max}+1)\rceil}$개 위치를 사용해 비트 격차 $d_m/M_{\rm len}$을 얻는다. [`StringCommitment.exists_bit_sender_with_scaled_gap`](../lean/OwfCommit/Strings/Security.lean#L72-L95)은 계산한 길이로 패딩 크기 $M_m=2^{\lceil\log_2(m+1)\rceil}$을 정해 정확히 $d_m/M_m$을 얻는다. 여기서 $m+1\le M_m\le 2(m+1)$이다.

### 외부 길이에 대한 원고의 증명

길이마다 $d_\ell$의 부호가 다를 수 있어, 길이를 무작위로 뽑은 뒤 격차를 그대로 평균하면 큰 격차들이 상쇄될 수 있다. 또한 [`LengthBridge.linear_scalar_example`](../lean/OwfCommit/Strings/External/BridgeEnvelopeScalar.lean)은 다항 시간에 생성 가능한 각 길이열에서 무시 가능한 값이 나오더라도 모든 길이에 공통인 상계가 자동으로 따르지는 않음을 보인다. 이 예는 수치 배열에 관한 것으로, 실제 송신자의 격차가 그런 배열을 이룬다는 주장은 아니다.

[원고의 외부 길이 증명](../paper/sections/assembly.tex#L195-L214)은 길이 $\ell$과 위치 $i$를 $\{1,\ldots,M_{\rm len}\}$에서 독립적으로 균일하게 뽑는다. $1\le i\le\ell\le m_{\max}$일 때만 $1^\ell$을 송신자에게 주고 $\ell$회 실행하며, 나머지는 0으로 센다.

분석을 위해 개봉 검증과 앞선 비트의 측정을 마친 상태를 확률 가중치 그대로 정화하고, 현재 비트에 따라 $\psi_0+\psi_1$로 나눈다. 현재 비트가 1이면 실패로 처리하고, 0이면 [반사](../paper/sections/preliminaries.tex#L135-L164) $\mathcal R=I-2E$에 [제어 큐비트 검사](../paper/sections/zero_knowledge.tex#L70-L93)를 적용한다. $E$는 판별자의 수락 검사를 확장해 얻은 사영이다. $V_1$은 **현재 위치에서만** 1로 유효하게 개봉하는지 검사한다. 그러면 비트 실험의 격차는

$$
\Delta_{\ell,i}=\tfrac12\lVert V_1\mathcal R\psi_0\rVert^2\ge0,
\qquad
|d_{\ell,i}|\le\sqrt{2\Delta_{\ell,i}}.
$$

모든 추첨 결과에 대한 평균을 $\Delta$라 하자. 각 항이 음이 아니므로 길이 $m$에 해당하는 항들만 남겨도 그 합은 $M_{\rm len}^2\Delta$ 이하이다. [원고의 마지막 부등식](../paper/sections/assembly.tex#L215-L227)은 코시–슈바르츠 부등식과 이 관찰을 결합한다.

$$
d_m^2\le m\sum_{i=1}^m d_{m,i}^2
\le 2m\sum_{i=1}^m\Delta_{m,i}
\le 2mM_{\rm len}^2\Delta.
$$

비트 결합성에 따라 이 균일 실험의 격차 $\Delta$가 무시 가능하고 $m\le m_{\max}<M_{\rm len}$이므로 $\sqrt{2M_{\rm len}^3\Delta}$가 모든 허용 길이에 공통인 무시 가능한 상계이다.

### Lean에서 첫 입력과 실행 횟수를 분리하는 방법

Lean도 같은 반사와 음이 아닌 격차를 사용한다. [`LengthPositive.positive`](../lean/OwfCommit/Strings/External/PositiveBase.lean)는 각 접두부 $y$에 대해 모든 개봉이 유효하고 현재 비트가 0인 부분을 사영 $P_y$로 고른다. 순수 상태 $\psi$에서의 점수는 $\tfrac12\sum_y\lVert V_1\mathcal R P_y\psi\rVert^2$이다. [반사와 참조계](../lean/OwfCommit/Strings/External/ReflectReference.lean), [두 경로의 교차항](../lean/OwfCommit/Strings/External/RailAlgebra.lean), [`LengthArm.gap`](../lean/OwfCommit/Strings/External/ArmGap.lean)을 통해 실제 비트 실험이 이 점수를 구현함을 증명한다.

혼합 상태와 고전 경로에 대해 평균한 점수를 $\Delta_{\ell,i}$라 쓰면 [`LengthPositive.gap_square`](../lean/OwfCommit/Strings/External/Positive.lean)는 $d_\ell^2\le 2\ell\sum_i\Delta_{\ell,i}$를 준다.

차이는 길이를 정하는 시점과 첫 입력에 있다. Lean에서 위치는 0부터 센다. 아래의 $g_B^{(2)}$와 $g_B^{(3)}$는 각각의 환원으로 구성한 단일 비트 송신자의 음이 아닌 격차이다.

1. **실행 횟수만 외부에서 정하는 경우.** [`LengthPool.exists_bit_sender_for_all_lengths`](../lean/OwfCommit/Strings/External/Universal.lean)은 송신자에게 길이를 알려 주지 않는다. 먼저 위치 $i$를 뽑고 $i\ge m_{\max}$이면 0으로 센다. $i<m_{\max}$이면 해당 위치에서 실제 수신자와 상호작용한 뒤 독립적으로 $j$를 뽑아 [`LengthTail.clamp`](../lean/OwfCommit/Strings/External/TailBase.lean)로 $\ell=\min(m_{\max},\max(i+1,j))$를 정한다. 두 난수는 각각 $\{0,\ldots,M_{\rm len}-1\}$에서 균일하지만 최종 길이는 위치에 따라 달라진다. 모든 허용 쌍 $i<\ell\le m_{\max}$가 적어도 한 번씩 나타나므로 $d_\ell^2\le 2m_{\max}M_{\rm len}^2g_B^{(2)}$이다. [`LengthPool.binding`](../lean/OwfCommit/Strings/External/Universal.lean)이 이 식으로부터 결합성을 얻는다.
2. **첫 입력도 외부에서 주는 경우.** [`PublicLength.exists_bit_sender_for_all_inputs`](../lean/OwfCommit/Strings/External/SignalBinding.lean)은 대화를 시작하기 전에 첫 입력 $1^s$를 정할 독립적인 난수를 하나 더 뽑고 [제어 공간을 넓혀](../lean/OwfCommit/Strings/External/SignalWiden.lean) 허용된 입력을 그대로 보존한다. 입력 $1^s$로 $\ell$회 실행한 격차를 $g_{s,\ell}$이라 하면 모든 $s,\ell\le m_{\max}$에서 $g_{s,\ell}^2\le 2m_{\max}M_{\rm len}^3g_B^{(3)}$이다. [`PublicLength.binding_with_public_length`](../lean/OwfCommit/Strings/External/SignalBinding.lean#L76-L78)에서 $s=\ell=m$으로 두면 원고의 경우가 된다. 원고는 처음부터 두 값을 같게 뽑으므로 독립 추첨에 따른 추가 손실 $M_{\rm len}$이 없다.

[`PublicLength.Circuit.simultaneous`](../lean/OwfCommit/Strings/External/SignalSimultaneous.lean)는 균일 송신자 하나와 다항 상계 $G,L$을 고정하면 $s\le G(n)$, $\ell\le L(n)$인 모든 쌍에 공통인 무시 가능한 상계 $\eta$를 준다. 정확히 $\ell$회 실행한 상태에서 앞의 $\ell$개 개봉만 검사한다. [`PublicLength.Circuit.Simultaneous.mean_abs_gap_le`](../lean/OwfCommit/Strings/External/SignalComplete.lean)는 두 값을 대화 전에 서로 연관되게 뽑는 임의의 분포에 대해서도 $|\mathbb E g_{s,\ell}|\le\mathbb E|g_{s,\ell}|\le\eta(n)$을 보인다. 대화 도중 관찰한 결과에 따라 종료 시점을 정하거나 길이마다 임의의 다른 프로그램을 지정하는 경우는 이 양화 범위에 들어가지 않는다.

[`PublicLength.Circuit.exists_generated_capacity`](../lean/OwfCommit/Strings/External/SignalBudget.lean)과 [`PublicLength.Circuit.eligible_of_prefix_support`](../lean/OwfCommit/Strings/External/SignalComplete.lean#L34-L39)은 실제로 도달하는 호출에 다항 비용 상계를 적용할 수 있음을 보인다.

길이 자체를 생성하는 비용은 별개다. [`CircuitPublicLength.separation`](../lean/OwfCommit/Circuits/Honest/PublicLength.lean#L109-L120)은 $2n+1\le m(n)\le2n+2$인 엄격히 증가하는 길이열 중에도 외부에서 길이를 받으면 보안과 실행 비용 조건을 만족하지만 길이 생성기는 존재하지 않는 예를 준다. 구체적인 회로 구성은 [회로 증명 안내](../lean/CircuitGuide.ko.md)를 참조하면 된다.

<a id="map-9"></a>

## 9. 유한 제어 프로그램과 균일 양자 회로 사이의 정확한 모사

[원고 서론](../paper/sections/introduction.tex#L93-L115)은 같은 유한 게이트 집합 위에서 유한 제어 프로그램과 균일 양자 회로로 정리를 서술한다. Lean의 두 출발점은 [유한 제어 정리 `Theorems.commitments_and_zk`](../lean/OwfCommit/Theorems.lean#L115-L133)과 [회로 정리 `CircuitTheorems.commitments_and_zk`](../lean/OwfCommit/CircuitTheorems.lean#L192-L251)이다. 두 정리는 같은 일방향함수에서 같은 커밋먼트 프로토콜을 얻는다. [비트 커밋먼트 정리](../paper/sections/introduction.tex#L34-L63)의 결론은 완전한 정확성, 계산 능력에 제한이 없는 수신자에 대한 통계적 은닉성, 균일 QPT 송신자와 구별자에 대한 붕괴 결합성이다. [NP 논증 정리](../paper/sections/introduction.tex#L65-L91)에서 올바른 증인을 가진 정직한 증명자와 상호작용하는 정직한 검증자는 확률 1로 수락한다. 거짓 문장에 대해서는 계산적 건전성이 성립하며, 참인 문장에 대한 검증자의 관점은 증인 없이 통계적으로 모의할 수 있다.

[계산 모형](../paper/sections/preliminaries.tex#L13-L13)은 균일한 **최악 다항 시간**을 요구한다. [상호작용](../paper/sections/preliminaries.tex#L41-L60)에서 정직한 참가자와 메시지는 고전적이며 공격자는 양자 메모리를 유지할 수 있다. 측정값에 따라 다음 동작이 바뀌므로 한 번의 호출에서 최종 비트의 분포만 같아서는 부족하다. 각 보고값과 그때 남은 양자 상태, 참조계와의 상관관계까지 보존해야 이후의 대화도 비교할 수 있다. [회로 증명 안내](../lean/CircuitGuide.ko.md)에서 이 모형의 정의와 예제를 볼 수 있다.

| 원고의 주장 | Lean에서 필요한 모사 방향 |
| --- | --- |
| [일방향성](../paper/sections/preliminaries.tex#L19-L37) | 환원이 만든 유한 기계 역산기를 균일 회로로 구현해야 회로에 대한 가정을 적용할 수 있다. 가정의 동치에는 반대 방향도 필요하다. |
| [결합성](../paper/sections/preliminaries.tex#L86-L112)과 [건전성](../paper/sections/zero_knowledge.tex#L51-L58) | 회로로 주어진 공격자에서 유한 제어 프로그램을 구성해 개봉 실험 또는 거짓 문장에 대한 수락 실험을 보존한다. |
| [정직한 실행과 모의 실행의 효율성](../paper/sections/introduction.tex#L107-L110) | 정직한 알고리즘과 증인 없이 동작하는 모의 절차에서 회로를 구성하고, 동작의 일치와 최악 실행 시간 상계를 각각 증명한다. |

### 같은 함수족에서 일방향성 가정을 옮기는 방법

[원고의 역산 실험](../paper/sections/preliminaries.tex#L19-L37)은 균일한 $x\in\{0,1\}^n$에 대해 $f_n(x')=f_n(x)$이면 성공한다. $x'=x$일 필요는 없다. [회로족](../lean/OwfCommit/Circuits/Uniform/CanonicalFamily.lean)에서는 결정적 다항 시간 튜링 기계가 단항 입력 $1^n$만 읽어 폭과 각 게이트의 종류·주소를 출력한다. 회로는 $f_n(x)$를 첫 선들에 적재하고 나머지는 0으로 초기화한다. 출력은 계산 기저에서 측정한 앞 $n$비트다. 입력과 출력의 위치가 겹쳐도 된다. 게이트 목록의 생성에는 함수값이 주어지지 않는다. [고정 게이트 집합](../lean/OwfCommit/Circuits/Gates/FiniteGateSet.lean#L15-L40)은 H, T, X, CNOT, Toffoli와 그 수반 연산을 사용한다. [CSLib Frontier의 회로](../lean/OwfCommit/Frontier/Basic.lean)에 [각 명령을 배치](../lean/OwfCommit/Circuits/Frontier/Physical.lean)해 측정확률이 같음을 증명한다.

* [`of_code`](../lean/OwfCommit/Circuits/Inverters/Flag.lean#L51-L56)는 유한 기계의 역산 결과를 성공 비트와 후보 $n$비트로 표현한다. 성공 비트가 0이면 중단이다. 이때도 임의의 후보를 반환하게 바꾸면 성공확률은 줄지 않는다. 따라서 항상 후보를 반환하는 모든 균일 회로의 성공확률이 무시 가능하면 원래 역산기의 성공확률도 무시 가능하다.
* [`to_code`와 `total_iff`](../lean/OwfCommit/Circuits/Inverters/Flag.lean#L56-L94)는 반대 방향의 변환과 두 성공 조건에 대한 일방향성의 동치를 준다. [`owf_iff_machine`](../lean/OwfCommit/Circuits/OneWayness.lean#L30-L56)는 모든 입력에서 정확히 계산하는 고전 평가기를 포함해 **동일한 $f$와 출력 길이 $d_f$**에 대해 두 가정이 동치임을 보인다. 중단을 보존할 때는 더 강한 등식이 성립한다. [`exact_law`](../lean/OwfCommit/Circuits/Inverters/FlagRepair.lean#L108-L118)는 출력된 회로 기술이 잘못된 경우도 실패로 처리하며, 각 입력에서 후보와 실패의 분포 전체를 보존한다.
* [`machine_security_of_circuit_owf`](../lean/OwfCommit/Circuits/OneWayness.lean#L72-L82)은 회로 가정에서 유한 제어 정리 `Theorems.commitments_and_zk`의 결론을 얻는다. 반대로 [`CircuitConsequences.of_machine`](../lean/OwfCommit/Circuits/Consequences.lean#L129-L143)과 [`CircuitTheorems.of_machine_one_wayness`](../lean/OwfCommit/CircuitTheorems.lean#L353-L361)은 유한 기계의 평가·역산 가정에서 회로 정리의 결론과 프로토콜의 등식을 얻는다. [`CircuitConsequences.security_with_transcripts_and_lengths`](../lean/OwfCommit/Circuits/Consequences.lean#L41-L66)은 대화 기록과 공개 문자열 길이도 다룬다. [원고의 문자열 따름정리](../paper/sections/assembly.tex#L161-L169)에서 $1^m$을 생성할 때와 첫 메시지 전에 입력으로 받을 때의 차이는 [8절](#map-8)에 설명했다.

[원고의 가역 평가](../paper/sections/preliminaries.tex#L62-L67)는 $U_f|x,z\rangle=|x,z\oplus f_n(x)\rangle$를 사용한다. [`Realizes.controlled_joint`, `Realizes.twice_joint`와 `access`](../lean/OwfCommit/Circuits/Simulation/Oracle.lean#L119-L165)는 제어된 호출의 작용과 두 번의 순방향 호출로 원상태를 복구하는 등식을 참조계까지 포함해 증명한다. 환원이 제어하거나 역으로 실행하는 범위는 자신이 구성한 사적 회로다. 외부 검증자와 그 검증자가 보관하는 실제 대화 기록은 이 연산에서 제외된다.

### 보안 실험과 회로 구현의 대응

회로 공격자를 유한 제어 프로그램으로 옮길 때는 [측정 지연](../lean/OwfCommit/Circuits/Control/Defer.lean)으로 기록별 행렬 원소를 맞춘 뒤 [후속 계산](../lean/OwfCommit/Circuits/Interactions/ContinuationAction.lean)을 결합한다. [송신자의 개봉 실험](../lean/OwfCommit/Circuits/Adaptive/Sender.lean)에서는 유효한 개봉을 선별한 상태와 비트 측정 전후의 점수 차이를 비교한다. [증명자](../lean/OwfCommit/Circuits/Ancillas/Graph.lean#L47-L124)에서는 거짓 문장만 생성한다는 조건, 생성 직후의 사적 상태와 이후의 대화 분포가 함께 보존된다. [검증자](../lean/OwfCommit/Circuits/Adaptive/Views.lean#L50-L76)에서는 남은 사적 상태와 참조계의 결합 상태를 비교한다.

[원고의 건전성 실험](../paper/sections/zero_knowledge.tex#L51-L58)은 문장 생성과 상호작용을 함께 평균한다. [`Result.soundness_with_preparation`](../lean/OwfCommit/CircuitTheorems.lean#L322-L331)에서 NP 관계에 대한 환원기를 먼저 고른다. 그 뒤 어떤 균일 생성기와 후속 증명자를 택하더라도 거짓 문장과 사적 상태를 함께 뽑아 실행한 실험의 수락확률이 무시 가능하다. 양의 확률로 생성되는 각 표본에 대해 보존되는 것은 두 구현의 조건부 실행 분포다. 건전성 상계는 생성 확률로 가중한 전체 실험에 적용한다.

정직한 알고리즘과 시뮬레이터에 대해서는 유한 제어 절차에서 회로를 구성한다. [정직한 실행](../lean/OwfCommit/Circuits/Frontier/Honest.lean)은 동전과 대화 경로를 고정해 비교한다. [시뮬레이터 구현](../lean/OwfCommit/Circuits/Frontier/Simulation.lean)은 선택한 모의 채널의 작용을 [임의의 결합 입력에서 정확히 보존](../lean/OwfCommit/Circuits/Simulation/SimulatorJoint.lean#L58-L59)한다. [실제 검증자의 출력과 모의 출력 사이의 추적 거리](../lean/OwfCommit/Circuits/Simulation/Simulator.lean#L37-L52)는 참인 표본에 대해 제한한다. 이 통계적 오차는 [7절](#map-7)의 양자 되감기와 반복 분석에서 나온다.

### 검증자의 사적 상태와 별도의 전체 공개 기록

[원고의 모의 증명](../paper/sections/zero_knowledge.tex#L209-L245)은 검증자의 현재 사적 상태에 각 라운드의 시뮬레이터를 차례로 적용한다. 그 상태에서 나중에 읽을 수 있는 정보는 [유한 제어 정리](../lean/OwfCommit/Theorems.lean#L67-L113)의 [`Readouts`](../lean/OwfCommit/Simulation/RetainedOutput.lean#L53-L65)가 다룬다. 검증자가 도중에 지운 메시지까지 출력하려면 실행 중에 복사해야 한다.

[원고의 별도 기록 절차](../paper/sections/zero_knowledge.tex#L247-L256)는 검증자에 기록 레지스터를 붙이고 이 확대된 검증자를 모의한다. [`Event`와 `watch`](../lean/OwfCommit/Transcripts/Simulation/Wire.lean#L21-L52)는 각 커밋먼트 교환에서 간선 번호·받은 메시지·응답 여부와 내용, 유효한 도전 비트, 전달된 응답, 중단을 기록한다. [공개 기록을 만드는 함수](../lean/OwfCommit/Transcripts/Simulation/TerminalHistory.lean#L51-L58)는 커밋 중 중단하면 도전 항목을 붙이지 않는다. 커밋을 마친 뒤 도전이 누락되거나 잘못된 경우에는 ‘도전 없음’을 기록한 뒤 중단한다. 추측 판정에 쓰는 0은 이 기록에 넣지 않는다. 공개 기록에는 검증자의 사적 난수나 내부 측정 이력을 따로 넣지 않는다. [`Logs.marginal`과 `Logs.replay`](../lean/OwfCommit/Transcripts/Simulation/Basic.lean#L41-L57)는 이 기록을 버리면 실제 검증자와 참조계의 원래 상태가 남고, 기록을 보관하면 유한한 상태 공간을 쓰는 갱신 규칙의 결과를 사후에 재현할 수 있음을 보인다.

Lean에서는 [기록 공간의 생성과 갱신 비용](../lean/OwfCommit/Transcripts/Encoding/Schedule.lean#L67-L96), [측정값을 시간순 공개 사건열로 바꾸는 판독기](../lean/OwfCommit/Circuits/Transcript/SlotsNetwork.lean), **사적 상태와 기록을 함께 출력하는 모의 회로**를 구분한다. [기록의 정확성](../lean/OwfCommit/Circuits/Transcript/Accurate.lean#L66-L87)은 실제 기록의 각 사건열에 대응하는 양자 상태와 그 확률을 보존하고, 모의 기록의 판독 실패 확률도 추적 거리로 제한한다. 시뮬레이터가 사적 상태만 보고 지워진 메시지를 추정할 수 있다는 가정은 쓰지 않는다.

[차원 처리](../lean/OwfCommit/Circuits/PrivateRegisters/Complete.lean#L30-L56)에서 사적 차원 $d$는 공개된 이진 입력이다. $d$가 2의 거듭제곱이면 그 큐비트 레지스터에서 실행한다. 나머지 차원에서는 검증자의 무응답 규칙에 따라 [1차원에서 기록 처리를 하고 사적 레지스터를 그대로 둔다](../lean/OwfCommit/Circuits/PrivateRegisters/Plan.lean#L28-L49). [통계적 오차 한계](../lean/OwfCommit/Circuits/PrivateRegisters/Secure.lean#L33-L50)는 임의의 유한 참조계와 얽힌 모든 허용 초기 상태에 적용된다. [`Accurate.full`과 `decoded`](../lean/OwfCommit/Circuits/PrivateRegisters/Secure.lean#L72-L95)는 전체 기록과 그 통계량을 사적 상태·참조계와 함께 비교한다.

### 공개 입력 길이마다 하나의 게이트 목록을 만드는 방법

[원고의 균일 회로](../paper/sections/introduction.tex#L93-L105)는 생성기와 회로가 받는 정보를 구분한다. 생성기는 공개 입력의 크기를 단항으로 받고, 실제 입력값은 회로의 선에 놓는다. 여기서 먼저 고정하는 길이 $N$은 해당 호출의 **부호화된 공개 입력 전체의 길이**다. 메시지 길이가 달라져도 매번 같은 게이트 목록을 쓰려면 [고정 길이 부호화](#map-fixed)가 필요하다.

| 확인할 점 | Lean의 구성과 등식 |
| --- | --- |
| 고전 입력을 받은 뒤 양자 회로를 고르는 프로그램을 미리 만들어 둘 수 있는가 | [두 정의와 `dynamic_iff_by_length`](../lean/OwfCommit/Circuits/Printing/Equivalent.lean#L28-L80)는 각 비트열에서 고전 기계가 게이트를 출력하는 경우와 길이만으로 미리 생성한 회로에 비트열을 적재하는 경우가 같은 채널을 구현함을 보인다. 이 등식은 한 번의 호출에서 입출력 사적 폭이 $p(v)$로 같은 채널을 비교한다. 폭은 외부 인터페이스가 지정한다. 단일 채널 등식에는 $p$의 계산 가능성이 필요 없으며, 실제 입출력의 시간 증명에서는 $p$를 다항 시간에 계산함을 별도로 확인한다. 두 경우 모두 임의의 참조계를 붙인다. |
| 필요한 선의 수가 입력마다 다르면 어떻게 하는가 | [공통 폭의 선택](../lean/OwfCommit/Circuits/Printing/Envelope.lean#L32-L83)은 출력기 실행 시간에서 출력 길이의 다항 상계를 얻고 각 게이트 주소를 보존한다. [고정된 배치](../lean/OwfCommit/Circuits/Uniform/StandardBlock.lean)에서 명령을 제어하고, [남는 선을 버린 결과](../lean/OwfCommit/Circuits/Printing/Trace.lean#L43-L62)가 같음을 보인다. |
| 역방향에 별도의 변환을 가정하는가 | [게이트 목록의 복원](../lean/OwfCommit/Circuits/Printing/Reify.lean#L30-L60)과 [입력 비트 준비](../lean/OwfCommit/Circuits/Printing/Online.lean)로 출력기를 구성한다. [`reverse_K`와 `Reverse.joint`](../lean/OwfCommit/Circuits/Printing/Reverse.lean#L54-L86)는 접미부 측정값별 행렬과 모든 접미부를 버린 뒤의 상태를 비교한다. |
| 측정과 거짓 문장 조건은 어떻게 되는가 | [`Realizes`](../lean/OwfCommit/Circuits/Printing/Adaptive.lean#L29-L68)는 작업선 측정값과 중간 기록을 함께 고정한다. [`retained`](../lean/OwfCommit/Circuits/Printing/Outcome.lean#L58-L83)는 확률을 곱한 사적 상태를 비교한다. [`false_iff`](../lean/OwfCommit/Circuits/Printing/False.lean#L30-L68)는 두 보조 비트까지 포함한 물리적 측정값의 지지집합 전체에서 양방향으로 성립한다. |

시뮬레이터의 [공개 질의](../lean/OwfCommit/Circuits/Printing/Request.lean#L37-L66)는 단항 $n$, 이진 사적 차원 $d$, 문장 $x$를 받는다. 증인과 참조계의 크기, 미리 계산한 그래프는 입력에 없다. [그래프 계산](../lean/OwfCommit/Circuits/Printing/GraphTable.lean#L59-L64)과 [문장 레지스터 준비](../lean/OwfCommit/Circuits/Printing/Loading.lean#L43-L69)를 포함한다. 매 반복에서 쓸 공간을 처음부터 예약하고 사적 상태를 해당 블록으로 옮겼다가 되돌린다. [`Block.exact`](../lean/OwfCommit/Circuits/Printing/Sequence.lean#L62-L90)로 각 반복 끝의 부분 추적을 회로 전체의 끝으로 미룬다.

[`PrintedCircuitSecurity.security_by_input_length`](../lean/OwfCommit/Circuits/PrintedSecurity.lean#L70-L121)의 `arguments`에서 선택한 시뮬레이터는 [길이별 회로와 고전 판독기](../lean/OwfCommit/Circuits/Printing/Machine.lean#L29-L75)를 쓴다. [`Comparison`과 `Complete`](../lean/OwfCommit/Circuits/Printing/Complete.lean#L37-L81)의 `joint`는 모든 공개 요청과 결합 입력에서 회로가 선택한 모의 채널을 정확히 구현한다는 등식이다. `accuracy`는 참인 표본에 대해 입력별로 출력한 회로와 길이별 회로가 **같은 모의 상태**를 내고, 실제 상태와 비교할 때 같은 무시 가능한 오차가 적용된다는 명제다. 회로로 변환하는 과정에서 원고의 통계 오차가 늘지 않는다.

출력 형식은 [`Observation`](../lean/OwfCommit/Circuits/Printing/Observe.lean#L30-L36)이다. 사적 차원 $d$, 기록의 가능한 측정값 수 $a$, 참조계 차원 $r$에 대해 차원 $(d a)r$의 결합 상태와 판독 함수 $\mathrm{Fin}(a)\to\mathrm{List}(\mathrm{Event})$를 함께 지정한다. [`capture`](../lean/OwfCommit/Circuits/Printing/Capture.lean#L37-L60)는 [기록 레지스터를 계산 기저에서 측정하고 임시 문장 레지스터를 버리는 채널](../lean/OwfCommit/Transcripts/Simulation/Readout.lean#L44-L57)을 적용한다. [`captured`](../lean/OwfCommit/Circuits/Printing/Capture.lean#L85-L89)는 이 출력이 모의 계획과 정확히 일치함을 보인다. 실제로 판독하는 값은 한 번의 실행에서 측정한 기록 번호 하나다.

### 길이별 회로의 보안 실험은 어떻게 비교하는가

[회로 정리 `CircuitTheorems.commitments_and_zk`](../lean/OwfCommit/CircuitTheorems.lean#L192-L251)은 [원고의 보안 실험](../paper/sections/preliminaries.tex#L69-L112)을 회로 참가자에 대해 해석한다. [`hardware`](../lean/OwfCommit/Circuits/Printing/Hardware.lean#L34-L60)는 주어진 균일 회로, 다항 시간에 계산할 수 있는 사적 폭과 고전 판독기에서 유한 제어 프로그램을 **구성**한다. 판독기는 공개 입력 뒤에 붙인 측정값을 읽는다. 각 보고값을 받은 뒤 수행할 계산까지 합성한 결과를 비교하므로 다음 동작이 앞선 측정에 의존해도 된다.

| 원고에서 비교하는 대상 | 회로에서 출발하는 구체적인 증명 |
| --- | --- |
| [4~6절의 개봉과 결합성](../paper/sections/preliminaries.tex#L86-L112) | [공개 입력과 한도](../lean/OwfCommit/Circuits/Printing/Sender.lean#L35-L79)를 정하고 [원래 회로의 행렬로부터 전송·준비·이진 판정](../lean/OwfCommit/Circuits/Printing/Port.lean#L25-L68)을 정의한다. [개봉 레지스터를 측정하지 않고 라벨을 계산](../lean/OwfCommit/Circuits/Printing/Game.lean#L33-L72)한다. `game_eq`는 송신자 회로 전체의 등식이다. 수신자의 중단 규칙별로 보유 상태의 법칙과 두 측정 실험의 점수가 일치하므로 [결합성이 따라온다](../lean/OwfCommit/Circuits/Printing/Game.lean#L81-L101). |
| [7절의 거짓 문장과 남은 양자 상태](../paper/sections/zero_knowledge.tex#L51-L58) | [초기 상태와 측정값의 관계](../lean/OwfCommit/Circuits/Printing/Origin.lean#L52-L69)는 $\sigma_b=K_b\lvert 0\rangle\langle 0\rvert K_b^\dagger$다. 결과 $b$의 확률은 $\operatorname{Tr}(\sigma_b)$다. [`weight`, `retained`, `false_iff`](../lean/OwfCommit/Circuits/Printing/Origin.lean#L103-L138)는 이 확률과 조건부 상태를 보존하고 양의 확률에만 거짓 조건을 요구한다. [생성기의 등식](../lean/OwfCommit/Circuits/Printing/Sample.lean#L50-L87) 이후에도 같은 상태에서 상호작용을 시작한다. [`strategy_eq`, `history_eq`, `program`](../lean/OwfCommit/Circuits/Printing/Prover.lean#L64-L123)은 접두부마다 표본과 생존 상태를 함께 보존한다. |
| [7절의 검증자와 참조계](../paper/sections/zero_knowledge.tex#L238-L256) | [직접 정의한 검증자의 작용](../lean/OwfCommit/Circuits/Printing/Verifier.lean#L107-L155)이 허용된 호출에서는 측정 결과별로 같고 그 밖에서는 둘 다 유휴 동작이다. [라운드, 반복과 전체 논증](../lean/OwfCommit/Circuits/Printing/Games.lean#L45-L81)으로 올린다. [`monitored`와 `actual_eq`](../lean/OwfCommit/Circuits/Printing/View.lean#L45-L77)는 모든 유한 기록 갱신 규칙의 결과를 먼저 맞춘 다음 [기록 재생 정리](../lean/OwfCommit/Circuits/Transcript/ReplayLabels.lean#L53-L90)를 사용한다. 기록 번호가 달라도 해독된 사건열의 의미로 비교할 수 있다. |
| 최악 다항 시간 | [단항 입력을 받는 생성기와 명령별 접근](../lean/OwfCommit/Circuits/Printing/Panel.lean#L30-L129)의 비용을 호출마다 더한다. [중단 가능한 송신자](../lean/OwfCommit/Circuits/Printing/SenderCost.lean#L63-L96), [증명자의 실제 요청열](../lean/OwfCommit/Circuits/Printing/ProverCost.lean#L59-L99), [검증자의 각 측정 경로](../lean/OwfCommit/Circuits/Printing/TraceCost.lean#L56-L173)와 [여러 시도](../lean/OwfCommit/Circuits/Printing/Attempts.lean#L71-L108)에 각각 다항 상계를 준다. [시뮬레이터 시간표](../lean/OwfCommit/Circuits/Printing/Clock.lean#L25-L76)는 헤더, 차원 선택, 회로 생성·읽기·실행, 어느 측정값이 나오더라도 그 값의 해독에 드는 시간을 모두 포함한다. |

[`Argument`](../lean/OwfCommit/CircuitTheorems.lean#L67-L85)는 NP 관계마다 같은 환원기 $D$로 완전성·건전성·통계적 영지식과 회로 비용을 증명한다. [`uniform_decoder_for_all_relations`](../lean/OwfCommit/CircuitTheorems.lean#L338-L346)은 기록 판독기를 함수족과 NP 관계보다 먼저 고를 수 있음을 보인다. 관계와 환원기, 검증자를 고른 뒤에는 [`Close`와 `Verifier.simulated`](../lean/OwfCommit/Circuits/Printing/View.lean#L79-L119)가 시뮬레이터 $M$을 하나 정한다. 문장 길이 상계 $c(n+1)^k$마다 무시 가능한 함수 $\varepsilon$ 하나를 택하고, 이 범위의 **모든 참인 표본**에 대해 모의 출력 $z$를 먼저 정한다. 그 뒤 선택하는 임의의 유한값 함수 $g$에 대해 다음 부등식이 성립한다.

$$
\tfrac12\bigl\|\rho^{\mathrm{real}}_{V,g(T),E}-\rho^{\mathrm{sim}}_{V,g(T),E}\bigr\|_1\leq\varepsilon(n).
$$

$T$는 공개 사건열, $V$는 검증자의 사적 출력, $E$는 그대로 둔 참조계다. 공개 입력과 검증자를 고정하면 [실제 기록](../lean/OwfCommit/Transcripts/Simulation/Full.lean#L41-L60)과 모의 기록에서 각각 유한 개의 사건열만 나올 수 있다. 두 집합의 합집합에서 서로 다른 사건열에 서로 다른 번호를 주는 $g$를 택하면 전체 기록을 비교할 수 있다. [시간표](../lean/OwfCommit/Circuits/Printing/Clock.lean#L25-L76)는 [공개 입력 크기](../lean/OwfCommit/Circuits/Printing/Request.lean#L37-L47) $n+|x|+\lceil\log_2 d\rceil$의 다항식으로 **모의 회로 실행과 공통 판독기가 사건열을 출력하는 데 드는 시간까지** 제한한다. 이후 임의로 지정한 $g$의 계산 비용에는 이 상계가 적용되지 않는다.

<a id="map-ports"></a>

### 같은 유한 제어 프로그램과 회로를 어떻게 한 실행에서 비교하는가

앞의 단일 채널 등식은 측정값을 잊은 뒤의 등식이다. [`Dialogue.Stack`](../lean/OwfCommit/Circuits/Printing/Stack.lean#L36-L72), [`Adaptive`와 `Fixed`](../lean/OwfCommit/Circuits/Printing/Dialogue.lean#L41-L64)는 그보다 많은 정보를 비교한다. 길이별 회로에서는 같은 길이에 같은 게이트 목록을 쓰고 마지막에 사적 레지스터 뒤의 선을 전부 측정한다. 측정값을 고전 기계에 주어 보고값을 얻는다. 중간 측정이 있는 프로그램 쪽에서는 조건부 게이트와 NAND 연산을 허용한다. 유한 제어 프로그램은 시간 한도를 둔 게이트 로더와 판독기를 실행한다.

세 정의 모두 다음 호출에서 쓰는 계산 $K$에 보고값과 **정규화 전의 보유 상태**를 넘긴 결과를 비교한다. $K$는 보고값을 보고 다른 동작을 선택할 수 있다. 확률 0인 가지는 기여하지 않도록 $K(y,0)=0$만 요구한다. 임의의 참조 차원과 사적 레지스터·참조계의 임의의 결합 연산자에 대해 성립한다.

| 연결 단계 | 무엇을 직접 증명했는가 |
| --- | --- |
| [유한 제어와 적응형 프로그램](../lean/OwfCommit/Circuits/Printing/Stack.lean#L42-L88) | `from_stack`은 원래 로더가 실제 읽어 낸 게이트열을 사용한다. 파싱 실패와 시간 초과도 원래의 무응답 동작이 된다. `to_stack`은 게이트 기계와 판독기를 함께 만든다. |
| [적응형 프로그램과 길이별 회로](../lean/OwfCommit/Circuits/Printing/Dialogue.lean#L66-L99) | `forward`는 측정 이력을 보관하고 조건부 명령을 유니터리로 만든다. 반대쪽은 기저 입력을 준비하는 게이트를 붙여 마지막에 한 번 측정하는 프로그램을 만든다. 양쪽 정의에 상대편 구현의 존재를 가정하지 않는다. |
| [남는 모든 선을 측정한 경우](../lean/OwfCommit/Circuits/Printing/Raw.lean#L42-L66) | [`Clean.row`](../lean/OwfCommit/Circuits/Printing/Clean.lean#L33-L51)에서 패딩과 컴파일러가 추가한 작업선은 0이고 공개 입력은 처음과 같아야 해당 행렬이 0이 아닐 수 있다. [`lifted`와 `zero`](../lean/OwfCommit/Circuits/Printing/ExactRows.lean#L64-L83)로 원래 각 결과를 전체 측정값에 일대일로 대응시키고 그 밖의 행렬이 0임을 증명한다. [판독기](../lean/OwfCommit/Circuits/Printing/Extract.lean#L28-L53)는 실제 관측자의 입력 길이를 계산해 필요한 앞부분을 읽는다. |
| [문장 생성기](../lean/OwfCommit/Circuits/Printing/CopyLaw.lean#L41-L89) | 실제 첫 요청을 바꾸지 않고 길이별 회로를 만든다. `Copy.faithful`은 전체 물리 선에서 확률이 양수인 결과가 정확히 어느 것인지, 확률과 보유 상태가 무엇인지, 거짓 문장만 낸다는 조건이 양방향으로 성립함을 보인다. [`joint`와 `law`](../lean/OwfCommit/Circuits/Printing/CopyJoint.lean#L57-L81)는 정규화한 사적 상태와 문장의 결합분포, 거짓 문장 표본의 분포 자체를 맞춘다. |

**검증자에게 크기를 주는 이유**는 [라운드 부호화](../lean/OwfCommit/Arguments/Verifiers/RoundInput.lean#L20-L22)에서 보안 매개변수가 이진수로 들어가기 때문이다. 실행 시간의 변수를 $r$, 원래 질의를 $u$라고 쓰자. $r$이 $|u|$의 다항식으로 제한된다고 가정할 수 없다. [`Form.direct`](../lean/OwfCommit/Circuits/Printing/Form.lean#L20-L59)는 $u$만 적재하고, `Form.framed`는 $1^r0\,1^{|u|}0\,u$를 적재한다. 후자의 회로 번호는 $r+2|u|+2$다. 두 값을 실제 질의에서 읽고 [접두부를 넣고 지우는 계산](../lean/OwfCommit/Circuits/Printing/Reframe.lean)도 증명한다. [`Dialogue.verifier_query_iff`](../lean/OwfCommit/Circuits/Printing/Character.lean#L33-L58)는 **원래 바이트를 읽는 기계**와 **두 길이가 붙은 입력을 받는 회로** 사이의 양방향 정리다.

[`Verifier.framed_of_program`과 `to_program`](../lean/OwfCommit/Circuits/Printing/VerifierIff.lean#L29-L97)에서는 한 기계와 한 회로족을 고정한 채 모든 질의를 비교한다. [`Active`](../lean/OwfCommit/Circuits/Adaptive/VerifierSource.lean#L32-L49)는 질의 길이가 $c(r+1)^k$ 이하이고 사적 차원이 2의 거듭제곱인 경우다. 이 조건을 만족하지 않으면 양쪽 모두 같은 차원에서 무응답 동작을 한다. [`Implements.monitor`와 `actual_eq`](../lean/OwfCommit/Circuits/Printing/ProgramView.lean#L37-L74)는 모든 기록 갱신과 반복 상호작용, 참조계 및 최종 기록 통계량까지 등식을 올린다. [`Argument.guarded_verifier`](../lean/OwfCommit/CircuitTheorems.lean#L93-L101)는 주정리가 준 `Argument`에 적용하는 따름정리다. 회로판과 원래 프로그램의 실제 출력이 일치하므로 [`Common`](../lean/OwfCommit/Circuits/Printing/Common.lean#L32-L62)에서 시뮬레이터를 한 번 고르고, 문장 길이의 다항 상계마다 같은 무시 가능한 오차를 양쪽에 함께 쓴다. 이 비교의 통계적 근거는 [7절](#map-7)의 양자 되감기 증명이다.

<a id="map-fixed"></a>

### 대화가 시작되기 전에 게이트 목록까지 정할 수 있는가

[원고의 회로 모형](../paper/sections/introduction.tex#L93-L105)에서는 공개 크기를 정하면 대화 내용을 알기 전에도 게이트 목록을 인쇄할 수 있다. [고전 메시지와 양자 메모리](../paper/sections/preliminaries.tex#L47-L60)를 쓰는 대화에서 이 성질을 구현하려면 측정값이나 대화 길이가 달라져도 같은 크기에 해당하는 입력을 만들어야 한다.

공개 크기를 $r$, [입력 칸의 폭](../lean/OwfCommit/Circuits/Adaptive/SenderFamily.lean#L28-L37)을 $L=c(r+1)^k+2$라 하자. 송신자와 증명자는 질의의 앞 $L$비트까지 읽은 값을 $w$로 쓴다. 검증자는 [길이 검사](../lean/OwfCommit/Circuits/Printing/Form.lean#L31-L39)를 통과한 질의 전체를 $w$로 쓰므로 $|w|\le L-2$다. [고정 길이 입력](../lean/OwfCommit/Circuits/Printing/Window.lean#L29-L49)은

$$
1^r0\,1^{|w|}0\,w\,1^{2(L-|w|)}
$$

이고 전체 길이는 항상 $r+2L+2$이다. [`Advance`](../lean/OwfCommit/Circuits/Printing/Advance.lean#L34-L64)는 $1^r$만 받는 한 기계가 실제 회로의 데이터 폭, 작업 폭과 게이트 목록을 인쇄한다는 명제다. 같은 크기에서 [회로 자체가 같다](../lean/OwfCommit/Circuits/Printing/Lists.lean#L27-L71). 실제 입력과 측정 결과에 따라 메시지와 남는 상태는 달라질 수 있다.

| 역할 | 역할별 회로와 보존하는 실험 |
| --- | --- |
| 비트 송신자 | $r=n$에서 초기화용 한 개와 후속 호출용 한 개를 정한다. [`FixedBit.game`](../lean/OwfCommit/Circuits/Printing/FixedBit.lean#L73-L98)은 준비 채널, 개봉 기저의 라벨 함수와 이진 판정을 구분한다. [유한 제어 송신자에서 출발](../lean/OwfCommit/Circuits/Printing/BitPrint.lean#L43-L73)하면 수신 프로토콜을 정하기 전부터 목록이 고정된다. [반대 방향](../lean/OwfCommit/Circuits/Printing/BitPrint.lean#L74-L85)에서는 프로토콜의 라운드 수에 다항 상계가 필요하다. 모든 공개 중단 규칙에서 [남은 상태의 법칙과 개봉 점수 두 개](../lean/OwfCommit/Circuits/Printing/FixedBit.lean#L45-L66)가 같고 [결합성이 동치](../lean/OwfCommit/Circuits/Printing/BitSupport.lean#L35-L64)다. |
| 문장 생성기 | 첫 호출이 실패할 때의 동작까지 반영한다. [`Origin.physical`](../lean/OwfCommit/Circuits/Printing/BootIff.lean#L25-L54)은 유한 기계의 결과마다 물리적 측정 주소를 지정한다. 같은 결과에서 나온 문장, 확률, 정규화한 보유 상태가 일치한다. [`false_samples_iff`](../lean/OwfCommit/Circuits/Printing/BootIff.lean#L73-L85)는 거짓 문장과 보유 상태의 결합분포 전체를 비교한다. 확률 0인 결과에 거짓 문장 조건을 붙이지 않는다. |
| 그래프 증명자 | $r=n$에서 첫 회로가 문장과 상태를 함께 만들고 같은 후속 회로가 응답을 담당한다. [`SameGames`](../lean/OwfCommit/Circuits/Printing/Station.lean#L83-L106)는 가능한 각 첫 표본을 고정하고 대화 길이마다 중단 또는 사적 상태의 분포까지 비교한다. [유한 제어 프로그램으로 가는 방향](../lean/OwfCommit/Circuits/Printing/Visits.lean#L29-L63)과 [회로로 가는 방향](../lean/OwfCommit/Circuits/Printing/Reached.lean#L28-L59) 모두 환원기와 프로토콜을 정하기 전에 끝난다. 따라서 [건전성도 동치](../lean/OwfCommit/Circuits/Printing/SameGames.lean#L29-L64)다. |
| 검증자 | [크기](../lean/OwfCommit/Simulation/SimulatorCost.lean#L100)는 $r=n+h+\lceil\log_2 d\rceil+1$이다. 여기서 $h$는 정점 수, $d$는 사적 공간 차원이다. [`Form.by_size`](../lean/OwfCommit/Circuits/Printing/Form.lean#L66-L75)는 그 크기에 길이를 맞춘다. [`unguarded`](../lean/OwfCommit/Circuits/Printing/Original.lean#L57-L67)는 회로에서 출발해 임의의 프로토콜에 쓸 기계를 만든다. [`at_clock`](../lean/OwfCommit/Circuits/Printing/Traffic.lean#L56-L90)은 구성한 프로토콜에서 도달하는 질의의 상계를 증명해 입력을 따로 제한하지 않은 유한 기계까지 포함한다. [실제 대화와 관찰자](../lean/OwfCommit/Circuits/Printing/SessionView.lean#L51-L94)를 기준으로 비교한다. |

**두 판독 규칙의 차이.** 유한 기계에서 그래프 증명자는 측정 비트열을, 비트 송신자는 측정 번호의 가변 길이 부호를 질의 뒤에 붙여 받는다. 반대로 고정 회로를 유한 기계로 옮길 때 비트 송신자의 측정값 위에 [항상 1인 선](../lean/OwfCommit/Circuits/Printing/MarkerMatrix.lean#L116-L157)을 한 개 둔다. 작업선이 $m$개이면 하위 두 자리를 예약한 주소의 부호 길이는 [항상 $2m+7$비트](../lean/OwfCommit/Circuits/Printing/Format.lean#L41-L66)다. 따라서 질의와 측정값의 경계를 다시 찾을 수 있다. [`read_code`](../lean/OwfCommit/Circuits/Printing/Decode.lean#L117-L127)가 이 복원을 검증한다. [남는 상태와 참조계](../lean/OwfCommit/Circuits/Printing/Kept.lean#L52-L124)는 측정 번호가 바뀌어도 일치한다.

**적용 범위.** [`Box.answer`](../lean/OwfCommit/Circuits/Printing/Box.lean#L37-L77)는 질의가 한도를 전부 채운 경우 측정 결과 자리에 0을 넣는다. 유한 기계를 변환할 때는 그 기계가 읽을 수 있는 범위를 덮도록 한도를 먼저 고른다. 이때 [뒤에 무엇을 붙여도 같은 답을 내는 성질](../lean/OwfCommit/Circuits/Printing/Realize.lean#L43-L73)을 사용한다. 이 약속은 대화 상대가 항상 짧은 메시지를 보낸다는 전제를 요구하지 않는다. [다음 절](#map-open)에서는 측정값을 위한 별도 테이프를 제공할 때 필요한 추가 논증을 다룬다.

[시계와 판독기 비용](../lean/OwfCommit/Circuits/Printing/BoxCost.lean#L77-L163)은 길이 상한 계산, 입력 검사, 패딩, 게이트 목록 생성과 읽기, 실행 및 측정 결과 처리까지 포함한다. [송신자](../lean/OwfCommit/Circuits/Printing/FixedBitCost.lean#L89-L116)는 모든 중단 양상에서, [증명자](../lean/OwfCommit/Circuits/Printing/StationCost.lean#L127-L167)는 양의 확률로 도달하는 기록에서 비용을 제한한다. [물리적 개봉 라벨과 보안 결론](../lean/OwfCommit/Circuits/Printing/FixedSecurity.lean#L69-L134)은 가역 라벨 회로와 연결한다.

[`Result.precomputed_verifier`](../lean/OwfCommit/CircuitTheorems.lean#L270-L277)는 관계와 검증자보다 먼저 공통 기록 판독기를 고른다. 같은 검증자를 가리키는 두 실행에는 [같은 모의 상태와 오차](../lean/OwfCommit/Circuits/Printing/Shared.lean#L33-L64)를 사용한다. **회로 모사가 정확하다**는 말은 표현을 바꾼 두 실제 실행이나 두 모의 실행의 일치를 가리킨다. 실제 실행과 모의 실행 사이에 원고의 무시 가능한 추적 거리 오차는 여전히 남는다.

모사에서는 H, T, X, CNOT, Toffoli와 그 수반 연산을 양쪽에 공통으로 쓴다. 따라서 게이트 집합을 바꾸는 근사 합성 오차가 없다. 이 등식을 적용할 때 필요한 조건은 균일 생성, 최악 다항 시간, 고전 메시지다. 검증자에게 허용하는 임의의 보조 상태와 참조계는 영지식의 입력 조건이며, 역산기나 거짓 문장 생성기에 비균일 조언을 주는 가정으로 쓰이지 않는다.

<a id="map-open"></a>

### 입력이 가득 찼을 때도 자기 측정값을 끝까지 읽을 수 있는가

[원고의 균일 QPT 참가자](../paper/sections/preliminaries.tex#L13-L13)가 [중간 측정과 고전 제어](../paper/sections/introduction.tex#L93-L105)를 사용할 때 공개 질의와 자기 측정값을 별개로 받을 수 있다. [`fullMove`와 `fullTwo`](../lean/OwfCommit/Circuits/Printing/FullReadout.lean#L32-L77)는 공개 입력에 질의의 앞 $L(n)$비트를 쓰고, 측정한 접미부 $h$를 항상 전부 판독한다. 같은 크기에서는 게이트 목록도 같다.

[경계 사례](../lean/checks/FullReadoutBoundary.lean#L37-L82)는 보안 매개변수가 1이고 입력 한도가 2비트인 항등 회로다. 질의 `00`을 채워 넣으면 패딩된 공개 입력은 `1011000`이다. 두 규칙에서 [똑같은 측정 결과가 확률 1로 발생](../lean/checks/FullReadoutBoundary.lean#L142-L166)한다. 그 첫 비트를 판정값으로 읽으면 [별도 테이프는 확률 1, 0으로 덮는 판독기는 확률 0으로 참을 출력](../lean/checks/FullReadoutBoundary.lean#L188-L209)한다. 그래서 같은 회로를 고정한 채 판독 규칙만 바꾸는 방법으로는 부족하다. 아래의 변환은 더 넓은 회로를 구성한다.

유한 기계는 질의 뒤에 측정 결과를 붙인 테이프 한 개를 읽는다. 임의로 긴 질의를 주면 다항 시간 안에 그 끝에 도달하지 못할 수도 있다. [측정값을 선택적으로 0으로 바꾸는 전처리](../lean/OwfCommit/Circuits/Printing/Mask.lean#L32-L77)를 넣으면 앞 절의 규칙을 전체 측정값을 읽는 관측기에서 그대로 실행한다. 반대 방향에서 **어떤 질의가 실제로 발생하는지**를 따져야 한다.

| 증명 순서 | 비트 커밋먼트 | 그래프 논증 |
| --- | --- | --- |
| 1. 실제 입력의 길이를 제한한다. | [도달 상태에 대한 귀납](../lean/OwfCommit/Circuits/Printing/BitWidth.lean#L44-L69)으로 지금까지 보낸 메시지, 응답과 제어 정보의 길이를 제한한다. [개봉 라벨](../lean/OwfCommit/Circuits/Printing/BitWidth.lean#L86-L115)은 기저 번호를 붙이므로 가능한 모든 유효 번호까지 계산한다. | [문장과 환원된 그래프](../lean/OwfCommit/Circuits/Printing/JourneyWidth.lean#L99-L134)의 크기를 제한한다. [간선별 대화 기록](../lean/OwfCommit/Circuits/Printing/JourneySteps.lean#L53-L123)의 크기 조건을 증명자가 보내기 또는 응답을 마친 다음에도 유지한다. |
| 2. 더 넓은 회로 하나를 구성한다. | [입력 재구성](../lean/OwfCommit/Circuits/Printing/Broaden.lean#L114-L156)에서 실제 질의의 길이보다 큰 다항식 $K(n)$을 고른다. 원래 회로는 여전히 $L(n)$까지만 받는다. | 같은 [행렬 비교](../lean/OwfCommit/Circuits/Printing/Extend.lean#L45-L96)를 사용해 양자 상태, 선택한 분기, 참조계까지 보존한다. 질의가 $L(n)$을 넘더라도 $K(n)$보다 짧으면 된다. |
| 3. 동일한 실험임을 증명한다. | [중단 없이 도달하는 상태에서의 일치](../lean/OwfCommit/Circuits/Printing/LiveOpening.lean#L37-L85)로 모든 공개 중단 규칙에서 두 점수와 보유 상태 분포가 일치함을 보인다. [`full_binding_iff`](../lean/OwfCommit/Circuits/Printing/FullReadoutBit.lean#L92-L125)가 결합성을 옮긴다. | [`journey`](../lean/OwfCommit/Circuits/Printing/Journey.lean#L70-L111)는 양의 확률로 나온 각 초기 문장과 사적 상태에서 실제 반복 횟수 안의 모든 접두사 분포를 보존한다. [`full_sound_iff`](../lean/OwfCommit/Circuits/Printing/FullReadoutPlays.lean#L108-L166)가 건전성을 옮긴다. |

두 경우 모두 라운드 수와 수신자의 응답 길이가 다항식으로 제한되어야 한다. [`responses hf`](../lean/OwfCommit/Circuits/Printing/Widths.lean#L31-L46)는 이 프로토콜의 모든 수신자 동전·대화·입력에 대해 길이 상계를 증명한다. 길이 제한은 프로토콜의 정의에서 따라오며 공격자가 보내는 메시지에 따로 약속을 요구하지 않는다. 그래프 회로를 유한 기계로 옮길 때는 환원과 프로토콜을 먼저 고른다. 만들어진 기계는 그 뒤 모든 크기, 초기 표본과 도전에 공통이다. [`SameGames`](../lean/OwfCommit/Circuits/Printing/Station.lean#L76-L97)와 [`SamePlay`](../lean/OwfCommit/Circuits/Printing/FullReadoutPlays.lean#L39-L80)의 차이가 여기 있다.

[판독기의 실제 입력과 실행 시간](../lean/OwfCommit/Circuits/Printing/FullReadoutCost.lean#L33-L95)은 모든 측정값에서 상계한다. [그래프 요청 기록](../lean/OwfCommit/Circuits/Printing/FullReadoutTrace.lean#L53-L96)은 이 판독기를 쓴 실험에서 직접 만들고, [비용](../lean/OwfCommit/Circuits/Printing/FullReadoutProverCost.lean#L94-L136)은 같은 거짓 문장과 초기 상태를 생성한 결과에서부터 계산한다. [`FullCommitment`와 `FullArgument`](../lean/OwfCommit/Circuits/Printing/FullReadoutSecurity.lean#L89-L150)는 같은 일방향성 가정에서 따라온다. [`Result.precomputed_verifier_and_both_readers`](../lean/OwfCommit/CircuitTheorems.lean#L285-L313)는 NP 관계마다 하나의 환원기를 택해, 대화 전에 게이트 목록을 정한 검증자와 두 판독 규칙을 쓰는 증명자에 대한 보안 결론을 함께 준다. 판독 규칙이 바뀌어도 비교에 쓰는 검증자의 출력과 시뮬레이터 선택은 그대로 유지한다.

<a id="map-trace"></a>

## 실제 사용 경로를 확인하는 방법

오프라인 HTML 대응표에서 원문을 연 다음 Lean 창의 **증명 경로**를 누르면 해당 구간과 겹치는 선언을 고를 수 있다. 경로에서 화살표가 있는 선언을 누르면 중간 보조정리의 원문도 펼쳐진다. 예를 들어 [비트 커밋먼트 정리](../lean/OwfCommit/Model/FixedExecution.lean#L36-L52)에서 `commitment`를 선택하면 `Theorems.commitments_and_zk`에서 호출한 줄부터 읽을 수 있다.

먼저 유한 제어 모형의 주정리와 회로판 주정리를 차례로 검색한다. 별도의 따름정리와 모형 변환이 출발점인 경우에는 그 이름을 맨 위에 표시한다. [검색할 출발점과 순서](map/map_routes.py#L15-L27), [Lean이 기록한 원문 위치](map/PaperRanges.lean)를 사용한다. 경로가 없는 곳에는 버튼이 나타나지 않는다. 선택한 출발점이나 원문 위치만으로 경로를 확인할 수 없는 경우도 있으므로 해당 증명이 쓰이지 않았다고 단정할 수는 없다.

[선언 참조 추출기](map/PaperReferences.lean)는 빌드한 Lean 환경에서 프로젝트 내부의 이름을 모은 뒤 각 선언의 타입과 본문에 나타나는 다른 이름을 기록한다. 귀납형과 생성자, 재귀 원리의 규칙도 포함한다. [경로 조회기](map/paper_paths.py)는 최단 경로 하나를 찾아 본문 또는 귀납형 관련 참조는 `→`, 타입 참조는 `⇢`로 표시한다. 아래 명령은 `--body-only`를 써서 타입만으로 연결되는 경로를 제외한다. `lean/`에서 빌드한 뒤 실행한다.

```powershell
lake env lean -j1 -DwarningAsError=true ../docs/map/PaperReferences.lean
python -X utf8 ../docs/map/paper_paths.py --body-only XorHybrid.parity_dephasing_telescope PublicModelAsymptotic.allocated_budget StringCommitment.exists_bit_sender_with_scaled_gap
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitConsequences.security_with_transcripts_and_lengths CircuitFreshGraph.Prover.supported
python -X utf8 ../docs/map/paper_paths.py --body-only --root PrintedCircuitSecurity.security_by_input_length PrintedCircuit.Static.dynamic_iff_by_length PrintedCircuit.Static.Initial.false_iff PrintedCircuit.Static.compile
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Sender.game_eq PrintedCircuit.Static.security PrintedCircuit.Static.actual_eq PrintedCircuit.Static.Verifier.cost PrintedCircuit.Static.Machine.timetable PrintedCircuit.Static.Origin.false_iff
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Dialogue.stack_iff PrintedCircuit.Static.Dialogue.verifier_query_iff PrintedCircuit.Static.Copy.Matches.joint PrintedCircuit.Static.Copy.Matches.law PrintedCircuit.Static.Verifier.framed_of_program
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.Argument.guarded_verifier PrintedCircuit.Static.Verifier.Implements.actual_eq PrintedCircuit.Static.Verifier.Implements.monitor PrintedCircuit.Static.Verifier.common_iff
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Verifier.Sessions PrintedCircuit.Static.Verifier.session_iff PrintedCircuit.Static.Verifier.reachable PrintedCircuit.Static.Origin.experiments_iff PrintedCircuit.Static.Origin.false_samples_iff PrintedCircuit.Static.Prepared.strategy_iff
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Window.FixedBit.binding_iff PrintedCircuit.Static.Window.FixedBit.raise PrintedCircuit.Static.Window.FixedBit.lower PrintedCircuit.Static.Window.Station.raise PrintedCircuit.Static.Window.Station.lower PrintedCircuit.Static.Window.Station.sound_iff
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.fixed_lists PrintedCircuit.Static.Verifier.at_clock PrintedCircuit.Static.Dialogue.sized_iff PrintedCircuit.Static.Window.FixedBit.session PrintedCircuit.Static.Window.Station.cost
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.Result.precomputed_verifier PrintedCircuit.Static.Verifier.Sessions.actual_eq PrintedCircuit.Static.Verifier.Sessions.monitor PrintedCircuit.Static.Verifier.shared_iff
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Window.FixedBit.full_binding_iff PrintedCircuit.Static.Window.FixedBit.short PrintedCircuit.Static.Window.sameOpening_live PrintedCircuit.Static.Window.Box.broaden PrintedCircuit.Static.Window.Box.mask
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.commitments_and_zk PrintedCircuit.Static.Window.Station.full_histories PrintedCircuit.Static.Window.Station.request_bound PrintedCircuit.Static.Window.Station.journey PrintedCircuit.Static.Window.Station.full_sound_iff PrintedCircuit.Static.Window.responses
python -X utf8 ../docs/map/paper_paths.py --body-only --root CircuitTheorems.Result.precomputed_verifier_and_both_readers PrintedCircuit.Static.Window.full_argument PrintedCircuit.Static.Window.Station.fullCost PrintedCircuit.Static.Window.Station.Full.result PrintedCircuit.Static.Window.Station.full_worst
```

예를 들어 문자열 결합성에 대한 출력은 다음과 같다.

```text
Theorems.commitments_and_zk → Theorems.string_commitment → StringCommitment.security_of_generated_length
  → StringCommitment.security_of_bit_commitment → StringCommitment.binding → StringCommitment.exists_bit_sender_with_scaled_gap
```

아래 수치는 타입에서 시작하는 간선을 제외한 `--body-only` 검색이다. 정리의 본문, 정의의 본문과 귀납형·재귀 규칙에 나타난 상수 참조만 따른다.

| 출발점 | 확인한 로컬 모듈 | 도달한 선언 이름 | 그중 정리 이름 |
| --- | ---: | ---: | ---: |
| `Theorems.commitments_and_zk` | 2,163 | 37,436 | 22,000 |
| `CircuitConsequences.security_with_transcripts_and_lengths` | 2,727 | 45,590 | 27,067 |
| `PrintedCircuitSecurity.security_by_input_length` | 2,777 | 46,124 | 27,408 |
| `CircuitTheorems.commitments_and_zk` | 2,879 | 47,295 | 28,150 |
| `CircuitTheorems.Argument.guarded_verifier` | 391 | 5,869 | 3,300 |
| `CircuitTheorems.Result.precomputed_verifier` | 477 | 7,959 | 4,251 |
| `CircuitTheorems.Result.precomputed_verifier_and_both_readers` | 629 | 9,748 | 5,267 |

마지막 세 행은 `CircuitTheorems.commitments_and_zk`에서 얻는 `Argument` 또는 `Result`를 전제로 받는 따름정리부터 따로 추적했다. 이 행에는 전제 자체를 구성하는 환원의 증명이 모두 포함되지는 않는다.

Lean은 같은 이름의 방정식 정리 등을 여러 모듈에서 만들 수 있다. 이름은 한 번만 세고, 복사본마다 다른 참조가 있으면 모두에 공통인 간선만 남겼다. 모듈 수는 출처가 하나로 확정되는 이름을 적어도 하나 방문한 모듈만 센 값이다. [경로 검사 예제](map/test_paper_paths.py)는 선언 순서를 바꿔도 결과가 같은지 확인한다.

자동 생성된 선언도 포함한다. 이 수는 독립된 수학 정리의 개수나 전체 빌드의 모듈 수와 다르다. 타입에 나타나는 이름만으로 그 정리의 증명을 사용했다고 단정할 수 없다. 본문에서 참조했다는 사실도 원고와 수학적으로 같은 증명이라는 보장은 주지 않는다. 그래서 위에서는 각 단계의 정의, 사용한 부등식과 매개변수를 별도로 비교했다. 외부 패키지까지 따라가는 [의존성 검사](../lean/checks/Dependencies.lean)와 커널 재검사는 따로 수행한다.
