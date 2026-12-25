# 모듈별 증명 안내

## 최종 정리와 보조정리

[최종 정리](V19Theorems.lean)와 [검사 방법](README.md)을 먼저 확인하면 이 안내의 각 가정이 어디서 쓰이는지 구분할 수 있다. 같은 결론을 여러 중간 모형에서 증명한 파일이 있다. 각 파일에 나타나는 입력 조건은 그 보조정리의 조건이다. 최종 정리에는 구체적인 프로그램과 계산 모형을 대입했다.

원고의 두 주 정리를 함께 보려면 `OwfCommit.V19Theorems.main`부터 읽으면 된다. 입력은 정확한 함수값을 내는 유한 기계와 그 기계가 계산하는 함수의 일방향성 가정이다. [타입 검사 예제](checks/Claims.lean)는 이 둘만 주고 비트 커밋먼트, [문자열 커밋먼트](#문자열-커밋먼트), 모든 NP 관계의 결론을 한 번에 얻는다. NP 관계는 각기 판정 기계를 갖고, 관계를 그래프로 바꾸는 환원기는 결론에서 따라온다.

| 단계 | Lean에서 증명한 내용 | 다음 단계와의 연결 |
| --- | --- | --- |
| CHV 하한 | 접두부가 [비어 있는 경우](V19BoundProofTail.lean)와 [모든 양의 길이](V19BoundProofEndpoint.lean)를 증명했다. 같은 송신자에서 [정직한 실행](V19BoundProofHonest.lean), [기록 0개와 1개](V19BoundProofSingle.lean), [기록 2개](V19BoundProofDouble.lean)의 확률을 비교했다. [마지막 측정](V19BoundProofSupport.lean)이 공개 기록과 호환되는 성공 쌍을 빠짐없이 보고함도 확인했다. | 이 하한은 완료했다. `V19BoundProofEndpoint.lower`는 `B = 4096`, `θ = 1/8`, `δ = 2⁻¹⁷`을 사용한다. 두 주 정리에서 `BranchTriangle` 입력을 제거했다. |
| CMSZ 추정과 복구 | [반복 추정](V19EstimateProofRepeat.lean)에서 같은 상태를 순서대로 두 번 측정할 때의 오차 상계를 증명했다. [복구 루프](V19RepairProofLoop.lean)는 허용 구간을 처음 통과하면 멈추며, [반복 한도](V19RepairProofCutoff.lean)에 남은 상태도 오차에 산입한다. [실제 기록 과정](V19RepairProofLaw.lean)에서 관측 실패를 포함한 모든 결과의 원래 확률을 사용한다. | 이 부등식들은 완료했다. [두 부등식을 결합한 정리](V19RepairProofEndpoint.lean)가 두 주 정리의 `Estimates` 입력을 대체한다. |
| 유한 기계와 가역 회로 | [여러 루틴의 합성](V19RoutineProofCalc.lean)과 [가변 길이 반복](V19RoutineProofTable.lean)으로 계산한 게이트열이 기존 [가역 회로의 실제 명령열](V19CircuitProofSchedule.lean)과 일치한다. [하나의 생성기](V19CircuitProofEmit.lean)가 모든 길이에 대해 정해진 시간만큼 실행하고 결과를 XOR한 후 작업 공간을 복구하는 회로를 출력한다. | [정규화](V19PadProofNormalize.lean)가 함수의 출력 폭 프로그램을 주고 [공개 해시 구성](V19TargetProofEndpoint.lean)이 해시의 코드와 폭을 결정한다. |
| 일방향함수의 출력 길이 | [독립 표본의 회로](V19PadProofSample.lean)로 [임의의 한 출력값에 모이는 확률](V19PadProofMass.lean)이 무시 가능함을 보였다. [원래 기계의 시간 한도](V19PadProofFrame.lean)로 폭을 정해 결과를 담고 [중첩된 난수 테이프를 보존하는 전처리](V19PadProofCompose.lean)로 [일방향성](V19PadProofPreserve.lean)을 증명했다. | [변환된 함수](V19PadProofNormalize.lean)에는 항상 정해진 폭을 출력하는 기계와 폭 프로그램이 있다. [이 함수를 쓰는 정리](V19PadProofEndpoint.lean)는 원래 함수의 `WidthCode d`를 요구하지 않는다. |
| 길이 보존 함수 | [정규화한 함수](V19PadProofNormalize.lean)로부터 [입출력 길이가 같은 함수](V19LengthProofEndpoint.lean)를 얻었다. 보안 매개변수는 계속 `n`이다. 공개 길이는 원래 출력과 `(n+1)^3` 이상인 엄격히 증가하는 다항식이다. | [성공확률 비교](V19LengthProofGame.lean)와 [표적 해시 감축](V19TargetProofTyped.lean)을 실제 [응답 프로그램](V19ConstructProofResponses.lean)에 연결했다. |
| 정직한 프로토콜의 기초 연산 | [공개 일정](V19HonestProofPrograms.lean)의 라운드 수와 테이프 길이 등 14개 값을 계산했다. [송신 테이프 최댓값](V19HonestProofMaximum.lean)은 임계값 조합을 열거하지 않고 층별 합으로 얻는다. [비트 내적과 몫](V19HonestProofBits.lean), [노드 해시와 마스크](V19HonestProofToeplitz.lean), [패딩을 확인하는 원상 입력](V19HonestProofImage.lean)을 유한 기계에서 계산했다. [다섯 기본 연산](V19HonestProofPrimitives.lean)과 라벨 대조에 대한 유한 프로그램도 구성했다. | [네 기계](V19HonestProofMachines.lean)를 완성했다. 보안 매개변수에 대한 시간 상계는 아래에서 도출한다. |
| 두 단계 개봉 트리 | [첫 개봉 및 두 번째 개봉의 성공 조건](V19HonestProofInverse.lean)을 재인코딩과 첫 트리 일치로 특성화했다. [트리 순회](V19HonestProofParse.lean)와 [디코딩 판정](V19HonestProofRead.lean), [공개 기록 복원과 트리 검증](V19HonestProofPublic.lean)을 다항시간 프로그램으로 구현했다. | [실제 송신 테이프의 복원](V19HonestProofTapeRead.lean)과 결합하여 두 번째 단계로 진행하는 조건도 판정한다. |
| 복사본 하나의 검증 | [공개 임계값](V19HonestProofDigits.lean)에서 [두 단계 트리의 검사 기준](V19HonestProofBlueprint.lean)을 생성한다. [첫 개봉](V19HonestProofChecked.lean)과 [확인 응답](V19HonestProofRecorded.lean), [최종 두 분기](V19HonestProofLocal.lean)의 수용 여부를 계산한다. | [디코더 성공 정리](V19HonestProofDecoder.lean)는 성공한 복사본의 검증 값과 공개 비트를 보장한다. 이 성질을 공유 검증의 입력으로 사용했다. |
| 공유와 반복 검증 | [전체 수용 조건](V19HonestProofShares.lean)을 복사본별 판정과 각 몫의 반복 간 일치, 패리티, 프레임 및 길이 검사로 분해했다. [복사본 추출](V19HonestProofSlots.lean)을 이용해 [공유 검증기](V19HonestProofVerify.lean)를 구현했다. | 공개 중단 검사를 적용하기 전의 검증기다. 짧은 입력의 예외 처리도 포함한다. |
| 공개 중단과 검증기 | [단계별 검사](V19HonestProofRules.lean), [분기와 패딩](V19HonestProofFormat.lean), [추가 개봉 검사](V19HonestProofOpeningGate.lean)에서 [매 교환의 판정](V19HonestProofNext.lean)을 구성했다. [모든 접두부의 검사](V19HonestProofStop.lean)를 결합해 [유한 기계 하나](V19HonestProofVerifier.lean)가 실제 프로토콜의 `verify`를 계산함을 증명했다. | `hf`, `Code I`, `WidthCode d` 아래에서 검증기는 완료했다. 실행 시간은 [직렬화한 입력](V19HonestProofWire.lean)의 전체 길이에 대한 다항식이다. 잘못된 대화 기록과 임의의 개봉 문자열도 포함한다. |
| 수신자 | [테이프 배치](V19HonestProofPlan.lean)에서 실제로 같은 비트를 읽는다는 등식을 증명했다. [두 단계의 응답](V19HonestProofReplies.lean)을 [각 복사본](V19HonestProofReplyWire.lean)에 연결해 [수신자 기계](V19HonestProofReceiver.lean)를 완성했다. | 검증기와 같은 가정에서 `reply` 계산을 완료했다. 모든 수신자 동전, 대화 기록과 송신 메시지에서 공개 중단을 포함한 응답이 같다. |
| 송신자 작업 실행 | [삼각 행 검사](V19HonestProofProcess.lean)와 [완료 기록 복원](V19HonestProofCompress.lean), [자식 조회](V19HonestProofChildren.lean)에서 [실행기](V19HonestProofInterpreter.lean)를 구성했다. 빈 메시지와 노드 완료를 구분하고 [저장량](V19HonestProofSpace.lean)은 최초 작업 목록과 대화 기록 길이에 선형이다. | 모든 작업 목록에서 원래 `send`와 `completion`을 계산한다. [실제 작업 목록](V19HonestProofJobData.lean)을 이 실행기에 연결했다. |
| 송신자의 난수와 개봉 | [두 단계의 배치](V19HonestProofTileGrid.lean)와 [테이프 구간](V19HonestProofTreeBits.lean)을 계산한다. [개봉 순서](V19HonestProofPreorder.lean)로 기록을 정렬하고 [공개 이미지와 두 개봉 문자열](V19HonestProofDisclose.lean)을 생성한다. [루트 복원](V19HonestProofResult.lean)은 실패 시 해당 예비 비트열을 돌려준다. | [공통 테이프의 접두부](V19HonestProofAdapt.lean)를 사용하는 각 복사본에 대해 [트리의 여섯 연산](V19HonestProofTreeSender.lean)을 구현했다. [마스크와 분기 메시지](V19HonestProofSendWire.lean), [각 분기의 개봉](V19HonestProofRevealWire.lean), [모든 복사본과 중단 처리](V19HonestProofSender.lean)를 포함한다. |
| 시간과 통신량 | [허용되는 첫 개봉의 크기](V19HonestProofPayload.lean)를 공개 규격의 이차식으로 제한했다. [모든 복사본에 공통인 다항식](V19HonestProofBudget.lean)과 [공개 중단 규칙](V19HonestProofTraffic.lean)으로 [정상 대화와 그 접두부의 직렬화 길이](V19HonestProofScale.lean)를 제한했다. [기계가 실행한 명령과 입출력](V19HonestProofRuntime.lean)을 [네 연산별 비용](V19HonestProofTiming.lean)으로 계산했다. | 유효한 기록에서는 보안 매개변수에 대한 상계를 얻는다. 모든 임의 입력에서는 실제로 받은 전체 입력 길이에 관한 다항식이 적용된다. [커밋먼트 정리](V19HonestProofEndpoint.lean)의 정직한 효율성 가정을 제거했다. |
| 순열과 NP 논증의 시간 | [이진 나눗셈](V19RankProofLong.lean)을 반복해 [후보가 순열 수보다 작은지](V19RankProofReduce.lean) 검사한다. [비트 수](V19RankProofWidth.lean)와 [허용되는 최대 순위](V19RankProofGreedy.lean)를 계산하고 [순열표](V19RankProofRoute.lean)를 생성한다. 선택 실패와 범위 초과 시 항등순열을 반환한다. | [두 기계의 실행과 입출력, 전체 후보 검사 비용](V19RankProofCost.lean)을 [NP 논증의 증명자 시간](V19RankProofEndpoint.lean)에 포함했다. 인덱스와 해시 폭의 상계, 정직한 효율성과 다섯 연산 비용을 별도 가정으로 받지 않는다. |
| 균일 회로와 평균 비교 | [선택 테이프의 가짓수](V19TapeProofWidth.lean)가 다항식 이하임을 보였다. [일곱 명령을 추가한 프로그램](V19TapeProofProgram.lean)은 입력 뒤의 끝 표시와 0을 지우고 [추가 시간](V19TapeProofRun.lean) 안에 기존 회로를 생성한다. [확률 비교](V19TapeProofSampling.lean)를 거쳐 [원래 기계 모형의 일방향성](V19TapeProofClosure.lean)을 적용한다. | [회로의 생성과 실행](V19CampaignProofEndpoint.lean)을 통해 각 요청 정밀도에서 하나의 유한 프로그램을 얻는다. 선택 테이프의 평균 확률을 보존한다. |
| NP 개봉 감축 | [하나의 고정 기계](V19OpeningProofController.lean)로 도달 가능한 제어 정보를 직렬화하면서 개봉 격차를 정확히 보존한다. [호출별 비교](V19OpeningProofHardware.lean)와 고정된 명령표 크기 상한이 있으면 무한히 많은 길이에서 역다항 이점을 유지하는 한 프로그램이 존재한다. | [초기 상태의 준비](V19BootProofEndpoint.lean)와 [최종 판독](V19LastProofClose.lean)을 조립한 [증명](V19ConstructProofDirected.lean)이 실제 증명자에 대한 개봉 감축을 준다. |
| 적응형 검증자의 시뮬레이션 | [균일한 난수 준비](V19DrawProofRound.lean), [질의와 응답 생성](V19QueryProofLive.lean), [측정 이력에 따른 제어](V19ScheduleProofEndpoint.lean)를 한 기계로 합쳤다. [양자 회로 조립](V19PathProofLayout.lean)은 사용한 명령을 지울 때 이미 추가된 측정 결과를 보존한다. | [성공 분기의 정확한 등식](V19CoherentProofCore.lean)과 [시뮬레이터의 통계적 보장 및 다항시간](V19CoherentProofNormalized.lean)을 증명했다. `D`와 `overlap` 전제는 제거했다. |
| 거절되는 라운드 | [공개 이진 입력](V19RoundProofInput.lean)에서 사적 레지스터 차원 $d$가 2의 거듭제곱인지, 필요한 큐비트 수가 기계의 실행 한도 이하인지 판정한다. 하나라도 실패하면 [모든 질의가 거절](V19RejectProofSession.lean)되며 [아다마르 게이트 하나](V19RejectProofPhysical.lean)의 성공 분기가 참조계를 포함한 원래 연산과 정확히 일치한다. | [한 고정 생성기](V19RejectProofCode.lean)가 거절 여부를 판정하고 두 경우를 모두 처리한다. 허용된 경우에는 [실제 회로](V19CoherentProofCore.lean)를 사용한다. |
| 게이트와 관측 기계 | [명령별 주소와 중복 검사](V19DecodeProofStep.lean), [유한 명령열 읽기](V19DecodeProofList.lean), [세 명령열의 재인코딩 검사](V19DecodeProofBlock.lean)를 결합했다. [초기 기계](V19DecodeProofSource.lean)와 [질의 기계](V19DecodeProofLoad.lean)의 실제 폭과 게이트열을 계산하고 [관측 결과](V19DecodeProofReport.lean)에서 시간 초과, 구분자 누락, 정상적인 빈 메시지를 구분한다. | [검증자 제어기](V19DecodeProofEndpoint.lean)가 공개 입력과 계산 가능한 질의·측정 비트에서 이 결과들을 계산한다. [명령 선택 회로](V19SelectProofLayer.lean)와 [한 단계의 작용](V19CoherentProofStage.lean)을 거쳐 [전체 제어 기계](V19CoherentProofMachine.lean)와 연결했다. |

[정규화된 함수의 보조정리](V19PadProofEndpoint.lean)와 [시뮬레이터](V19CoherentProofNormalized.lean)를 출발점으로 사용한다. 실제 해시와 두 감축은 [응답](V19ConstructProofResponses.lean)과 [실험](V19Complete.lean)에서 얻는다. [NP 판정 기계와 검증 회로의 동치](V19MachineNPEquivalence.lean)와 [증인 보존 환원](V19NPReduction.lean)을 통해 일반 NP 관계에 대한 정리를 얻는다.

원래 함수와 출력을 그대로 유지하는 경우에는 [커밋먼트](V19HonestProofEndpoint.lean)와 [NP 논증](V19CoherentProofEndpoint.lean)에 `WidthCode d`가 추가로 필요하다. 새 함수는 평가기가 실제로 출력한 비트열과 그 길이를 기록한다. 두 입력이 새 함수에서 같은 출력을 내면 원래 함수에서도 출력이 같다. 역방향은 요구하지 않는다.

[폭 계산의 반례](V19AverageProofWidth.lean)는 입력 길이가 다항식 이하인 가족 중 정확한 선택 테이프 길이를 계산할 유한 프로그램이 없는 경우를 보인다. 새 증명에서는 [물리 테이프의 길이](V19TapeProofWidth.lean)만 계산한다. 논리 테이프의 길이가 일치하도록 끝 표시가 뽑히는 경우만으로도 다항 배수 이내의 확률 비교가 가능하다. [그래프 변환의 반례](V19OpeningTerminalFrontEnd.lean)도 추상적인 크기 조건의 한계를 보인다. 두 반례는 각 인터페이스에 대한 결과이며, 원고의 보안 명제에 대한 반례는 아니다.

### 재현

최종 결과와 중간 보조정리의 전제는 [Scope.lean](checks/Scope.lean)에 함께 출력한다. [README의 재현 절차](README.md#재현)에 따라 현재 소스 전체를 빌드하고 검사할 수 있다.

### 정직한 실행의 정확한 길이

[일정 공식](V19HonestProofGrid.lean)은 트리를 쓰는 길이와 짧은 입력의 예외 처리를 모두 포함한다. [층별 합](V19HonestProofLevels.lean)은 각 층의 노드 수와 한 노드의 비용을 곱해 더한다. [두 단계의 시드 길이 합](V19HonestProofSeeds.lean)은 내부 노드와 루트에서 임계값에 무관하다. 잎에서는 `2*depth n+4`를 선택하면 가장 긴 송신 테이프를 얻는다. [수신자 비트 수와 라운드 수](V19HonestProofCalendar.lean)는 실제 삼각 행렬과 노드별 교환 횟수로 센다.

[대화 기록](V19RoutineProofHistory.lean)은 길이가 서로 다른 송신과 응답을 각각 프레임에 담는다. [행 판독](V19HonestProofRow.lean)은 피벗 앞의 0, 피벗의 1, 나머지 길이를 검사한다. [역대입](V19HonestProofLookup.lean)은 마지막 행부터 한 행씩 처리하며, 빈 문자열과 거절을 구별하는 비트를 달고 계산한 뒤 원래 프로토콜의 출력 형식으로 돌려놓는다. [Ops](V19HonestProofPrimitives.lean)는 OWF 계산과 출력 길이 코드, 공개 키 해시의 계산 코드에서 출발해 다섯 함수의 값을 임의의 입력에 대해 계산한다.

[두 개의 입력을 읽는 순회](V19HonestProofCursor.lean)는 첫 개봉이 정하는 트리 모양으로 두 번째 개봉을 읽는다. [복원 정리](V19HonestProofForest.lean)는 노드 하나에 반복 한 번이면 충분하다는 것을 보인다. 같은 프로그램은 첫 개봉만 주어진 경우에 두 번째 입력을 0으로 채워 사용한다. [저장량 계산](V19HonestProofAccount.lean)에서 부모를 만든 뒤 남는 데이터는 자식들의 데이터 합과 부모 자체의 크기 이내다. [판독 결과](V19HonestProofRead.lean)는 원래의 두 디코더와 같은 입력을 수용하며 잘못된 입력에도 [실행 상계](V19HonestProofParse.lean)가 적용된다.

[공개 일정과의 대조](V19HonestProofStamp.lean)는 입력 길이, 인덱스 길이, 시드와 해시의 길이 및 행 디코더의 성공 여부를 각 노드에서 확인한다. [선택된 코드](V19HonestProofCodec.lean)는 모양이 맞지 않으면 규정된 라운드 수보다 한 쌍 더 긴 기록을 사용해 대조를 실패시킨다. [헤더](V19HonestProofHeaders.lean)의 수용 여부와 필드도 원래 메시지에서 읽는다.

[기계 실행](V19RoutineProofTotal.lean)은 정지 여부, 실제 실행한 명령 수와 출력 비트열을 계산한다. 정상적으로 빈 결과를 낸 경우와 시간 초과를 구별한다. [일방향함수 평가](V19HonestProofClassical.lean)는 정해진 시간 안에 정확한 길이의 응답이 있을 때만 그 결과를 쓰고 나머지 경우에는 기존 의미론대로 0을 쓴다.

### 유한 명령표에서 생성한 XOR 회로

[입력 장치](V19CircuitProofInit.lean)는 길이 표시와 비트 값을 두 구역에 배치한다. [한 단계](V19CircuitProofTick.lean)는 프로그램 카운터와 각 스택의 유효성 및 데이터 비트를 갱신한다. [출력 장치](V19CircuitProofRead.lean)는 정지 여부와 정확한 길이를 함께 확인한다. [회로의 행렬 성분](V19CircuitProofXor.lean)은 입력과 임의의 참조계가 보존되며 출력에만 결과가 XOR됨을 나타낸다. 정해진 시간에 멈추지 않거나 출력 길이가 다르면 출력은 그대로다.

[해시 기계](V19HashProofMachine.lean)는 수신한 키와 입력을 각 기대 길이보다 한 비트 더 읽으면 초과 길이를 판별할 수 있다. [정직한 송신 메시지](V19HashProofCoherent.lean)와 결과가 같고, [생성기](V19HashProofEndpoint.lean)가 내놓는 직렬화된 회로를 기존 디코더로 읽으면 이 계산을 구현한 물리 회로가 된다. 이 정리의 입력은 기본 해시의 계산 방법이다. 목표 충돌 저항성을 도출하는 단계는 [표적 해시 증명](V19TargetProofTyped.lean)에 있다.

### 위상 회로의 생성과 시간 상한

[argumentFromForward](V19CheckedArgument.lean)는 두 폭과 순방향 회로만 출력하는 기계를 입력으로 받는다. [주소 분할](V19PhaseProofTree.lean)은 빌린 비트를 쓰는 다중 제어 연산을 다섯 정수로 나타낸다. [반복문](V19PhaseProofWalk.lean)이 하위 작업 네 개를 처리하고, [역방향 순회](V19PhaseProofSweep.lean)가 X 게이트를 역순으로 출력한다. [출력 일치 정리](V19PhaseProofBits.lean)는 게이트 순서, 역연산 비트, 목록의 끝 표시까지 비교한다.

입력은 단항으로 쓴 두 폭과 종료 표시가 붙은 순방향 회로다. 이 입력이 `m`비트이면 [후처리기](V19PhaseProofAssemble.lean)는 정지 명령까지 `5000*(m+1)^4+1`단계 안에 끝난다. [기계 연결](V19StackProofPipe.lean)에 필요한 순서 복원은 `2*m+1`단계다. [charged](V19PhaseProofEndpoint.lean)는 구문 분석과 실제 되감기 회로 구성 및 실행까지 합한 비용이 공개 라운드 크기의 다항식 이하임을 보인다. 이 상한은 순방향 생성기와 그 회로의 정확성을 가정한 NP 논증 정리에 사용된다.

## 중간 모형의 정리와 구현

이 절의 중간 정리는 균일 회로를 매개변수로 받아 각각의 보장을 분리한다. `V19CircuitArgument.argumentFromAverageInversion`은 CHV 역상 찾기의 성공확률을 실제 도전과 난수에 대해 평균낸 값으로 커밋먼트의 collapse-binding을 도출한다. 모든 계산 경로에서 두 회로의 상태가 같음을 보일 필요가 없다. 여기에 NP 개봉 감축의 수락확률 비교를 주면 완전성, 계산적 건전성, 참조계와 얽힌 검증자 입력에 대한 통계적 영지식과 라운드당 다항 보조 공간을 얻는다. `argumentFromAverageAndCalls`는 같은 평균 역상 성공확률 조건에서, 개봉 감축이 역다항 이점을 보존하고 실제 시뮬레이터 회로가 각 호출을 요구 오차 안에서 구현한다는 전제로 원고의 다항 시뮬레이터 시간까지 도출한다.

적응적 검증자의 두 명령표는 라운드 입력 크기에 맞춰 실행한다. `V19InputSizedGateExample.separates`는 이 선택이 필요한 경우를 보인다. 보안 매개변수만으로 실행 시간을 제한한 각 기존 프로그램에 대해, 새 모델의 한 고정 프로그램이 첫 큐비트를 뒤집고 기존 프로그램은 영 상태를 유지하는 다항 메모리 폭이 존재한다. `V19InputSizedController.coherent`는 두 명령표가 주어진 입력에서 실제로 읽을 수 있는 접두부만 써서 같은 계산을 가역적으로 수행함을 증명한다.

`V19CHVQueryReflection.gate_eq`는 CHV가 되감기에 쓰는 질의를 빈 레지스터와 응답의 Kraus 열을 교환하는 반사로 정한다. 이 질의에 대한 이상적 게임의 하한을 `V19BoundProofEndpoint.lower`가 증명한다. `V19CHVPivotColumnsSupport.triangular_word_restrict`는 두 번의 송신에서 생길 수 있는 기록들만 보관해도 행의 중첩과 역질의를 포함한 연산열이 같음을 보인다. `V19OpeningTerminalFrontEnd.exists_front_without_vertex_decoder`는 기존 `BinaryCompiler`의 다항 크기 및 시간 필드만으로 실제 그래프의 정점 수를 계산할 수 없음을 보인다. `V19UniformDirectedCompiler.Compiler`는 명제와 증인을 쓰는 두 유한 명령표를 받고, `V19DirectedIdentityCompiler.target_eq`는 해밀턴 순환 입력에 대해 원래 감축과 같은 그래프가 나옴을 확인한다.

`V19ReversibleOWF.of_owf`는 OWF 전제의 평가기로 입력을 보존하면서 함수값을 출력 레지스터에 XOR하는 다항 크기 가역 회로를 만든다. `V19DirectedStatementEdge.statement_entry`는 명제 입력에서 지정된 간선의 값을 계산하고 보조 레지스터를 복원한다. `V19OpeningTerminalExecution.machine_score`는 개봉 비트의 측정 여부에 따른 두 전체 실험의 수락확률을 각각 실제 마지막 판독 회로의 간선 평균으로 표현한다. 한 고정 프로그램에서의 비교는 [마지막 개봉 증명](V19LastProofClose.lean)과 [초기화 증명](V19BootProofEndpoint.lean)을 통해 얻는다.

`V19PhysicalGateCall.action`은 실제 명령표를 질의에 실행하고 출력에 적힌 원래 폭에서 세 게이트 목록을 모두 검증한다. 성공하면 첫 목록을 공통 레지스터에서 실행하고, 시간 초과 또는 잘못된 출력이면 항등연산을 한다. 두 경우 모두 작업 비트를 지운다. `reported`는 원래 환경에서 같은 결과를 보고하는 분기들을 합하면 외부 참조계와 얽힌 입력에서도 같은 상태가 나옴을 보인다. 전체 실행에 대한 대응은 [물리적 계산](V19CampaignProofEndpoint.lean)과 [검증자 회로](V19CoherentProofCore.lean)를 참조한다.

송신자와 증명자의 한 명령표는 와이어 주소가 적힌 게이트열을 내보내고 다른 명령표는 측정 결과로부터 공개 메시지나 개봉 값을 계산한다. 허용 게이트는 H, T, X, CNOT, Toffoli 및 그 역연산이다. `V19UniformSender`와 `V19SharedOpeningProgram`은 실제 실행 단계 수에서 회로 크기와 메시지 길이의 다항 상계를 도출한다. `V19ExactOpeningCompiler`에서는 증명자를 모사해 두 개봉을 만드는 송신자 프로그램 하나가 모든 충분히 큰 보안 매개변수에서 같은 분기 상태를 구현하면 된다. 같은 송신자 및 증명자에 대해 `V19CircuitArgument.argumentApprox`는 개봉 회로에 근사 오차를 허용한다.

`V19CircuitArgument.argumentFromOpeningScores`는 개봉 비트를 측정한 실험과 측정하지 않은 실험의 수락확률을 비교한다. 원고의 간선 감축에서 두 확률의 차가 항상 0 이상임을 증명했다. 따라서 건전성에는 이 차이의 양의 방향만 보존하면 된다. `argumentOfTransfer`에서는 그 차이가 역다항 이상인 길이가 무한히 많을 때, 그중 무한히 많은 길이에서 한 고정된 송신자의 차이도 역다항 이상이면 된다.

`V19OpeningCoinSender.circuit`은 Hadamard 측정으로 간선, 반복 번호, 모의 수신자의 난수를 고른다. 이어서 선택된 간선에서 외부 수신자와 통신하고 남은 간선을 실행한다. 새 명령으로 얻은 개봉 상태는 원래 준비의 비대각 성분까지 보존한다. `V19OpeningCoinSender.score`는 기존 이진 개봉 회로의 두 수락확률을 각각 복원한다. `V19OpeningLiveSend`는 저장한 그래프와 증명자 제어 상태를 비트열에서 복원하여 원래 게이트 생성기와 관측기를 호출한다. `V19OpeningLiveObserver`는 측정된 비트의 폭을 검사하고 같은 실행의 보고와 비공개 상태를 보존한다. `V19OpeningSourceResponse.reflected_placed_word`는 응답 반사를 원래 증명자의 응답 회로, 기저 좌표 교환, 그 회로의 역연산으로 표현한다. 제어된 T 및 H의 고정 게이트 구현은 각각 3개와 17개의 명령을 쓴다. 전자는 영 상태의 보조 비트를 원상복구한다. `V19OpeningCommonLayout`은 두 도전의 반사를 하나의 입력 레지스터에서 실행하고, 응답을 서로 직교하는 두 부분공간에 둔다. 도전별 작업공간 크기가 다르거나 비공개 메모리가 0큐비트여도 같은 배치를 쓴다. `V19OpeningCommonLayoutCore.rotationWord_columns`는 첫 도전의 응답 회로를 거꾸로 실행한 뒤 둘째 도전의 응답 회로를 실행하면, 원고의 전체 그래프 응답을 사이클 응답으로 바꾸는 연산과 일치함을 증명한다. 실제 증명자에서 최종 판독까지의 연결은 [개봉 감축](V19ConstructProofDirected.lean)에서 사용한다.

`V19OpeningRequestBudget.reached_request`는 외부 수신자를 호출할 때 넘기는 이력과 저장 상태의 전체 인코딩 길이를 다항식으로 제한한다. 여기에는 이후 간선에서 중단되는 실행도 포함된다. 선택한 간선에 도달했을 때의 기록만으로 상계를 증명하므로 뒤의 커밋먼트까지 완료되었다고 가정할 필요가 없다.

CHV 추출기의 시작 상태는 `V19CHVStartupPadding.uniform_prepares`에서 원래 송신자의 게이트열로 준비한다. 추가 와이어는 영 상태로 남고 게이트 수는 보존된다. `V19CHVStartupRouting.native_startupSend_embedded`는 준비 직후의 송신 게이트를 같은 배치에서 실행해, 중단을 포함한 원래 보고 분포와 각 측정 분기의 양자 상태를 복원한다. 송신 게이트의 와이어 주소를 바꾸어 참조계와 두 기록용 레지스터를 보존한다. [공유 기록기의 실제 동작](V19RecordProofFull.lean)과 [응답 연결](V19ConstructProofResponses.lean)이 도달하는 상태에서의 비교를 제공한다.

검증자 시뮬레이터는 순방향 회로가 실제 사용하는 작업공간에서 되감기를 수행한다. `V19MeasuredSimulator`에서는 두 가지를 확인한다. 이상적인 순방향 연산 후 성공으로 판정한 분기가 원래 검증자와 같은 양자 연산을 주어야 하고, 생성된 회로가 영 상태로 초기화한 작업공간에서 그 이상적인 연산을 근사해야 한다. 전자는 행렬 단위에서, 후자는 초기화한 열의 연산자 노름에서 확인하면 참조계가 있는 모든 입력에 대한 보장이 따른다. 원래 검증자의 측정 연산자 목록에는 결과에 영향을 주지 않는 영 연산자를 임의로 덧붙일 수 있다. `V19VerifierScope`와 `V19VerifierScopeWitness`는 그 목록에서 작업공간을 정할 경우 초다항 개수의 큐비트를 요구할 수 있는 예를 증명한다. 이 예의 성공 분기는 참조계를 포함해 정확히 ρ/2이며 작업 비트 하나에 H를 한 번 적용해 구현한다. `V19ScopeGenerator.registration`은 하나의 유한 명령표가 모든 공개 입력에 대해 이 회로와 되감기에 쓰는 두 위상 회로를 출력한다는 사실까지 증명한다. `V19ProtocolVerifier.registrationFor`는 첫 수신 동작에서 중단하고 지정한 고정 회로로 비공개 상태를 처리하는 검증자 계열을 다룬다. 검증된 주소 조건을 만족하는 회로는 환경 비트를 쓰고 버릴 수 있다. 성공 분기는 참조계를 포함해 원래 채널 출력의 정확히 절반이다. 이 결과는 커밋 라운드 수와 무관하며 `V19CircuitArgument.argumentForAbortingVerifiers`에서 v19 프로토콜에 직접 적용된다.

`V19CircuitArgument.argumentFromMeasuredBranches`는 임의의 검증자에 대해, 생성된 회로의 순방향 계산에서 추측이 맞은 분기의 출력을 직접 비교한다. 여기에 쓰는 출력은 성공 확률을 가중치로 보존한 양자 상태다. 참조계와 얽힌 입력에서 두 출력을 구별할 이득이 무시할 만큼 작으면, 통계적 은닉성으로부터 되감기와 전체 반복 실행의 오차도 무시할 만큼 작다는 결론이 따른다. 두 회로의 작업공간 크기는 달라도 된다. `V19MatchedKrausError.native_tested_gap`은 성공 분기의 Kraus 연산자를 같은 환경에 표현한 뒤 두 행렬의 연산자 노름 차로 이 이득을 상계한다.

`argumentForMeasuredChallenges`는 정해진 수신자 난수로 v19 커밋먼트를 끝까지 실행하고, 비공개 회로의 환경을 측정해 그래프 도전을 고르는 검증자에 대해 시뮬레이터를 구성한다. 검증자는 개봉 응답을 받은 뒤 비공개 상태에 항등 채널을 적용한다. 이 계열에서는 도전 비트가 입력 양자 상태에 의존해도 성공 분기의 출력이 원래 비공개 채널 출력의 정확히 절반이다. 적응적 검증자의 경우 `V19AdaptiveVerifierProgram`은 두 개의 고정된 유한 프로그램에서 각 동작을 읽는다. 프로그램은 지금까지의 간선별 기록과 새 메시지에 따라 응답, 도전, 개봉 후 처리, 중단 처리를 바꿀 수 있다. 비공개 레지스터는 큐비트로 구성하고 각 호출에는 보안 매개변수에 대한 다항 시간제한을 둔다. `V19AdaptiveVerifierBranch`는 각 동작의 측정 결과와 남는 양자 상태가 실제 게이트열의 계산과 일치함을 참조계까지 포함해 증명한다. 이 동작들을 연결한 `V19AdaptiveVerifierTree.matchedTree_branch`는 성공과 실패 양쪽의 출력 상태를 원래 실험과 일치시킨다. 추측 비트와 송신자 난수는 새 큐비트에 Hadamard를 적용해 얻으며, 순열 추첨 횟수에는 원고의 상한을 적용한다.

`V19AdaptiveRoundWorkspace.simulation`은 적응적 검증자를 상대로 전체 반복의 통계적 시뮬레이션과 라운드당 보조 큐비트 수의 다항 상계를 함께 증명한다. 이 정리는 v19 커밋먼트의 통계적 은닉성을 원고의 기존 증명에서 도출한다. 각 실행은 실제로 관측한 결과만 순서대로 기록한다. 도중에 중단된 실행을 구분할 수 있고, 서로 다른 측정 결과가 같은 공개 메시지를 내더라도 두 기록은 구분된다. 추측이 빗나가면 두 CNOT을 각 메모리 비트와 빈 기록 비트에 적용해 원래 상태를 기록으로 옮긴다. `V19AdaptiveMismatchReset.failure_branch`는 이 기록을 버린 뒤 참조계에 남는 상태까지 원래 실패 분기와 일치함을 보인다. 이 정리에서 사용하는 유니터리는 기록된 경로의 연산으로 정해진 열을 완성해 얻는다. `V19AdaptiveInstructionSelectorDictionary`는 이진 레지스터에 저장된 주소로 게이트와 역게이트를 선택한다. 범위 밖 주소에서는 항등 연산을 하고, 두 주소가 중첩된 입력에서도 연산 뒤 보조 비트를 복원한다. 한 명령을 선택하는 데 드는 게이트 수는 데이터 큐비트 수의 다항식으로 제한된다. [적응적 제어 기계](V19CoherentProofMachine.lean)와 [라운드 조립](V19CoherentProofCore.lean)에서 다음 주소의 계산과 전체 실행을 연결한다.

`V19CircuitArgument.argumentFromAdaptiveCalls`는 생성된 회로의 오차를 검사할 때, 한 경로를 따라 실행한 각 호출의 오차와 실제 회로가 결과를 지정된 레지스터에 쓰는 과정의 오차를 합산한다. 가능한 측정 이력의 개수는 오차 상계에 곱해지지 않는다.

원고는 IH 한 행을 수신자의 도전과 송신자의 응답으로 쓴다. Lean의 고정 길이 실행은 이를 두 슬롯으로 나누고, 첫 분기에서 사용하지 않는 슬롯을 빈 문자열로 채운다. `V19TrafficCalendar`는 공개 중단 규칙으로부터 값이 정해지는 필드를 찾아 생략한다. 실제 값이 다르면 그대로 저장한다. `V19TrafficCursor.scheduleArray_eq`는 트리와 전체 작업 목록을 만들지 않고도 슬롯을 선택하며, 필요한 분기 비트는 기록에서 직접 읽을 수 있음을 보인다. 공개 메시지가 없는 시점에도 로컬 시계는 진행하므로 공격자의 비공개 측정과 중단은 보존된다. `V19CompactOpening.score_wire`는 개봉 비트 측정 유무 각각의 성공확률이 같음을 보인다. `V19CompactReceiver.views_reindex`는 두 커밋 비트 각각에 대해 수신자의 기억과 참조계를 포함한 최종 상태가 공개 기록의 이름만 바꿔 일치함을 보인다. `V19TrafficRecords.complete`는 정상 매개변수에서 끝까지 도달한 압축 실행의 공개 메시지를 원고의 모든 복사본으로 읽을 수 있음을 증명한다.

`V19FairTapeMachine`은 독립인 공정 비트를 뽑아서 OWF 도전값 뒤에 붙인다. 테이프 폭은 기초 해시의 입력·출력 길이 프로그램에서 계산하며 이 계산의 다항 비용을 포함한다. 송신자 구별 측정의 반사는 유한 차원에서 구성한다. NP 건전성에서 `V19NPApproximatePrefix.SenderCode.score_error`는 초기 상태의 오차와 이전 메시지에 따라 고르는 각 송신 측정, 개봉 준비 및 판독의 오차를 두 개봉 실험의 수락 확률까지 전파한다. 시뮬레이터는 초기화한 열의 오차가 $2^{-n}/10$ 이하이면 한 반복의 측정 오차가 $2^{-n}$ 이하임을 보인다. 이 오차는 반복 횟수만큼 전체 상계에 더해진다.

`V19CheckedCommitment`는 CHV 추출 하한과 CMSZ 추정·복구 부등식을 증명해 사용한다. 이 중간 정리에는 실제 게이트를 출력하는 CHV 역산기, 각 NP 증명자에서 개봉 송신자로 가는 구현, 각 검증자에 대한 순방향 회로의 구현 증명이 필요하다. `V19CandidateDilation.Certificate.ofStages`는 역산기가 실제 준비하는 공동 상태의 축약 밀도가 원래 준비 상태와 같으면 임의의 유한 참조계를 허용한다. 준비·실행·판독 단계를 합친 회로와 실제 게이트열 사이의 오차를 보이면 같은 역상 판독 확률에 대한 인증을 얻는다. 출력 플래그와 역상이 이미 지정한 레지스터에 기록된 경우, `V19CandidateReadoutRegister`는 직접 판독하거나 서로 겹치지 않는 출력 레지스터로 옮기는 구현을 제공한다. 후자는 $3(n+1)$개의 CNOT을 쓰며 환경의 크기와 무관하다. 앞선 계산이 실제 CHV 결과를 그 자리에 기록한다는 조건이 필요하다. `V19CandidateReadout`의 일반 판독표 구현은 모든 입력을 다루지만 표의 크기가 보안 매개변수에 대해 다항이라는 보장은 별도로 필요하다. 정직한 실행의 비용과 그래프 환원의 비용은 [정직한 실행 시간](V19HonestProofTiming.lean)과 [NP 환원](V19NPReduction.lean)에서 각각 증명한다. 길이마다 작은 회로를 따로 주는 것만으로는 일반적인 균일 구현을 도출할 수 없다. `V19SemanticUniformity.exists_pointwise_family`에서는 각 길이에서 X 한 번 이하로 구현되는 비트열을 골라도, 고정 프로그램 각각이 무한히 많은 길이에서 성공확률에 $1/2$ 이상의 오차를 낸다. 이 예에서는 목표 비트열에 균일성 조건을 부과하지 않는다.

소스의 공개 복사본을 고른 뒤, 실제 송신자와 IH 직전까지 상호작용하여 도전값과 독립인 상태를 만든다. `V19CHVSourceInput.selected_measured_run`은 그 상태에서 읽은 송신 기록, 조건부 양자 상태, 중단 확률을 함께 계산한다. `V19CHVHonestExecution.score_eq`는 여기서 정직한 IH 수신자와 상호작용한 뒤 두 개봉을 관측한 성공확률이 원고의 `pairMass`와 같음을 보인다. 되감기 뒤의 상태는 정직한 상호작용에서 생길 수 있는 상태와 다를 수 있다. `V19CHVReturnedOracle.returned_le`는 그 상태를 임의로 두고 원래 두 개봉을 관측하는 회로와 전체 증인을 반환하는 회로를 비교한다. 첫 라벨이 목표면 해당 증인을 읽고, 다른 라벨이면 원래 복구와 두 번째 개봉을 수행한다. `V19CHVNativeInversion.lower`는 반환된 증인의 원래 지문 난수가 균일하다는 사실을 이용해, 같은 실행에서 실제 OWF 도전값을 역산할 확률의 하한을 얻는다.

`V19CHVUniformTarget`은 실제 공동 개봉에서 서로 다른 두 유효 라벨과 증인을 읽는다. 역상 추출기는 원래 표적에 대응하는 증인을 반환하고, 성공 여부는 출력 후에 평가한다. 성분과 복사본을 고정하면 시드 및 태그로 만든 표적을 독립 균일 비트열로 바꾸어도 성공확률이 같다. `V19CHVStrategyCoins`는 공정한 비트로 전략을 뽑으며 범위를 벗어난 값에서는 중단한다. 이 선택으로 인한 성공확률 손실은 두 배 이내다. 공개 정확도에서 정직한 나머지 라운드 수는 정수 연산 `Nat.clog`로 계산한다. `V19CHVDiscreteCut.depth_eq`는 이 값이 CHV의 실수 로그 식에서 얻은 정지 위치와 정확히 같음을 증명한다. `V19CHVIdealStrategy`에는 라운드별 되감기, 한 차례의 기록, 새 표적으로 이어지는 되감기와 정직한 나머지 라운드의 실행 순서가 들어 있다. 원문에서 제곱근을 취하는 공간을 보존하기 위해 `V19CHVFullSpaceNode`는 빈 작업공간에서 출발해 같은 라운드의 기록과 되감기를 모두 실행한 뒤에만 그 공간을 버린다. `V19CHVRetainAncilla.adaptive`는 이 두 단계의 가지 연산을 임의의 외부 참조계에 대해 증명한다.

`V19CHVGlobalPadding`은 깊이마다 하나의 공용 작업 레지스터를 할당한다. `V19CHVPaddedRead`는 그 공간에서 이진 응답을 읽었을 때 평균 Gram 행렬의 제곱근과 역제곱근, 성공과 중단을 포함한 기록 연산이 원래 행과 일치함을 보인다. `V19CHVInitialMixture.senderState`는 목표 선택 전에 소스 준비의 모든 결과를 하나의 정규화된 상태에 담는다. `V19CHVScheduleComparison`은 각 노드에서 보고된 상태와 종료 측정이 대응하면 최종 점수도 같음을 증명한다. 한 라운드의 되감기와 기록 후 되감기는 각각 실패를 포함한 모든 세부 출력에서 원래 실행과 같은 상태를 준다. `V19CHVRetainedTag.padded_next_state`는 세부 출력을 보관한 채로 다음 라운드의 빈 레지스터를 사용할 수 있음을 보인다. `V19CHVHistoryRouter.publicGate_native_injection`은 공개 대화 기록과 현재 행만 질의로 받아, 도달 가능한 기록에서 원래 송신자와 동일한 유니터리를 적용한다. `V19CHVCutTerminal.accepting_trace`는 임의의 중단 깊이에서 보관한 태그와 공개 기록으로 정상 종료를 복원하고, 이후 정직한 라운드와 마지막 공동 개봉의 수락 가중치를 계산한다. 중단된 경로의 수락 가중치는 0이다. `V19CHVAdaptiveComparison.from_prefix`는 임의의 도달 가능한 접두 기록에서 시작하여 마지막 공동 개봉까지, 같은 공개 응답을 낸 모든 비공개 경로의 수락 가중치를 합하면 원고의 실행과 정확히 같음을 보인다. 한 번 중단된 경로는 이후 표적이 바뀌어도 수락될 수 없다. `V19AdaptiveTheorem.fixedProbability`는 준비 상태와 무작위 전략 선택까지 평균한 추출 확률에 이 등식을 적용한다. 표적을 독립적으로 균일하게 뽑은 실험의 확률도 같다(`V19CHVPhysicalTarget.uniformPhysicalProbability_eq_paper`). `V19CHVProgramEquivalence`는 두 실행의 프로그램을 직접 비교한다. 입력이 아직 정규화되지 않은 가지 상태에서도 각 전략과 그 균일 혼합의 종료 점수가 일치한다.

`V19CHVCommonGame.honestProbability_eq`와 `extractionProbability_eq`는 정직한 실행과 추출 실행에서 같은 송신자, 같은 정규화된 준비 상태와 같은 마지막 측정을 사용한다. 두 실행 모두 같은 위치에서 나머지 IH 행을 새로 균일하게 뽑는다. 마지막 측정은 표적을 입력받지 않고 두 개봉을 함께 출력한다. 정직한 실행은 두 개봉이 성공했는지 검사하고, 추출기는 원래 표적에 해당하는 증인을 고른다. `V19CHVIdealBound.LowerBound`는 이 두 확률에 대한 CHV 명제 4.12의 정량 하한을 전제로 명시한다. `paper_estimate`는 이 하한을 주는 고정 매개변수와 양의 상수가 있으면, 모든 공격 프로그램과 보안 매개변수에 같은 상수를 써서 두 주 정리에 적용할 수 있음을 보인다. 해당 하한과 매개변수는 [하한 증명](V19BoundProofEndpoint.lean)에서 얻는다.

`V19InverterInstrument.challenge_law`와 `V19PooledInverterInstrument.native_law`는 선택한 한 복사본과 전체 복사본에서 양자 instrument가 실제 OWF 도전값에 반환하는 분포를 증명한다. 각 고정 정밀도에서 원래 계산 모형의 단일 균일 기계가 역상 성공확률을 해당 역다항 오차 이내로 구현하면 `V19PrecisionInverter.Implementation.oneWay`를 적용할 수 있다. [평균 성공확률 등식](V19CampaignProofEndpoint.lean)과 [해시 응답](V19ConstructProofResponses.lean)을 통해 두 구현을 함께 사용한다.

실제 기록기의 정지 상태에서 `V19HeavyNativeReadout.readout`은 소스의 선택된 인덱스와 함수값의 분포를 원고의 개봉 실험에 연결한다. 이전 복사본이 사용한 슬롯과 송신자가 얽힌 상태, 공개 중단, 저장 로그를 모두 포함한다. CHV 추출기에 넘길 정확도는 공개 입력 길이에서 계산하며 모든 복사본이 그 값을 공유한다. `V19FixedCHVExtraction.ofCalibration`은 패딩을 포함한 평균 이중 개봉 성공률이 공개 하한에 도달하면 이 정확도를 넘는 복사본을 역다항 확률로 뽑는다는 사실을 사용한다. 원고는 전체 혼합에 CHV를 한 번 적용한다. Lean에서는 무작위 복사본에 적용하므로 성공 하한에 복사본 선택 확률이 한 번 더 곱해진다. `V19FixedCHVBudget.calibration`은 그 하한도 역다항임을 보인다.

루트에서 문자열을 읽을 때는 수신자의 새 난수를 사용한다. 기록기는 각 루트에 들어갈 때 비공개 시행 슬롯을 새로 준비한다. 소스에서 이 과정을 미리 실행할 때는 빈 보조 레지스터와 슬롯을 교환해 옛 내용을 보관할 수 있다. `V19RootResetSwap.reset_joint_channel`은 보조 레지스터를 추적 소거하면 이 가역 회로가 같은 초기화 연산을 구현함을 보인다. `V19RootBankResetReference.afterRoot_kept`는 각 준비 결과에서 송신자와 외부 참조의 결합 상태가 보존됨을 보인다. `V19FreshRootStopped.stopped_blank`는 그 뒤 실제 정지 시점에 사용할 슬롯이 비어 있음을 보이고, `V19FreshRootReadout.reachedRootLaw`는 그 슬롯에서 읽은 문자열의 분포를 원고의 개봉 실험과 연결한다. 한 루트의 최대 시행 횟수만큼 슬롯을 두면 충분하다. `V19FreshRootSetup.Setup.entrance`는 루트 진입 전후의 추측 성공 확률이 같음을 보인다.

`V19Grid.schedule`은 공개 임계값을 전부 열거하고, 각 위치에 v19의 두 단계 트리를 설치한다. 복사본들은 같은 코드를 독립적인 테이프로 실행한다. `V19Parameters.root_marginals`는 마지막 트리 층의 겹침으로부터 두 단계의 루트 분석에 필요한 확률 하한을 얻는다. `rootIndex_widths`는 이 분석이 선택한 루트의 두 해시 길이가 공개 프로토콜의 정수 계산과 같음을 보인다. 고정된 공개 트리에 맞춰 개봉을 검사하며, 두 번째 개봉에서 자식 수나 해시 폭을 바꾸면 해당 모양 검사를 통과할 수 없다. 마지막 패킷의 한 비트 마스크에는 `V19Grid.maskUniversal`이 직접 적용된다.

`V19PublicTheorem.protocol`은 원고의 공개 중단 규칙을 적용한다. 첫 IH 행, 각 응답과 확인 메시지, 키와 마스크의 길이, 두 번째 분기로 가기 전에 공개된 첫 개봉을 순서대로 검사한다. 잘못된 메시지가 나오면 이후 송신은 빈 문자열이고 개봉은 거부된다. `PublicStop.Rule.observe`는 처음 잘못된 메시지까지 공개 기록을 복원한다. `V19PublicTheorem.perfectlyCorrect`는 모든 정직한 테이프에서 검사가 통과함을 보인다. 기존 고정 길이 코드가 첫 빈 행 뒤에도 첫 번째 분기의 개봉을 수락할 수 있었던 경우는 `NativePublicAbort.compare_decoders`에서 비교한다. `PublicStopHiding`은 공개 중단 뒤에도 통계적 은닉 오차가 그대로 유지됨을 보인다. 결합성 증명은 수정된 프로토콜을 공격하는 동일한 프로그램의 상태를 공개 기록별로 투영하고, 중단한 기록의 질량을 0으로 둔다.

은닉성 증명에서 첫 개봉을 고정하면 남은 입력의 분포가 바뀐다. `V19SourceProtocol`은 잎에서 이 변화를 직접 계산한다. 선택한 버킷의 원소에 대한 첫 단계 상계를 얻고, 양의 확률로 개봉된 함수값에서는 그 역상에 균등한 분포를 사용해 두 번째 단계 상계를 얻는다. `V19SubtreeStep.attains_parent`는 일곱 자식의 상계에서 부모의 상계를 도출한다. 이때 부모의 임계값을 만족하는 모든 자식 패턴을 원래 확률에 따라 합산한다. `V19RecursiveHiding.first_final_attains`는 첫 단계에서 이 귀납을 선택된 트리의 전체 깊이까지 수행한다. `V19RecursiveTape.readChildren_joint`는 그때 쓰는 각 자식의 전체 테이프 분포를 실제 송신자 테이프에서 도출한다. 개봉 뒤에는 `V19OpenedRecursion.second_attains`가 각 노드의 첫 개봉 기록과 그 실행 순서를 입력받아, 양의 확률을 갖는 개봉에 대해 두 번째 단계의 귀납을 수행한다. `V19SubtreeWire.assembled_native_wire`는 실제로 완료되는 각 기록에서 자식 실행을 합쳤을 때 수신자의 응답 확률과 비공개 출력이 보존됨을 증명한다.

`V19MembershipTape.pattern_law`는 선택된 송신자 테이프에서 읽은 루트 자식들의 소속 비트가 개봉 전에 독립임을 보인다. `V19SelectedOpening.recognize`는 양의 확률로 도달한 첫 개봉 기록에서 같은 비트들을 복원한다. 따라서 첫 개봉을 통과하면서 남은 나쁜 기록의 총확률은 원래 이항분포의 꼬리확률 이하이다(`V19CheckpointMass.bad_mass`). 어느 단계에서든 루트가 비공개 출력을 완성하지 못해 예비 난수열을 쓰면, 특정 공개 기록에 도달한 확률은 모든 예비 출력에 균등하게 나뉜다(`V19FirstRows.firstPrior_eq`, `V19CompletedRows.measuredBlock_eq`).

`V19SelectedRootRead.actual_eq_planned`는 같은 송신자 테이프와 같은 공개 기록에서 첫 단계의 실제 출력과 귀납 증명의 출력을 비교한다. 모든 소스가 먼저 실행되고 그 뒤에 내부 노드들이 실행되는 순서를 따른다. 두 번째 단계에서는 `V19ParsedOpening.checkpoint_parsed`가 실제 첫 개봉 기록에서 공개된 함수값과 각 노드의 실행 이력을 복원한다. 이 공개 정보 아래에서 원래 입력은 각 역상 집합에 균등하게 분포하고 두 번째 단계의 난수는 독립이다. `V19SecondIdentification.completed`는 그 조건부분포에서 계산한 각 완료 기록의 확률에 첫 개봉의 원래 도달 확률을 곱하면 실제 실행에서 측정한 확률이 됨을 보인다.

`V19PublicHiding.statisticallyHiding`는 이렇게 두 단계의 실행을 연결해 공개 중단 규칙을 포함한 프로토콜의 통계적 은닉성을 증명한다. 정리의 입력은 함수족, 목표 해시 키를 비트열에서 읽는 표현, 실행 모형이다. `V19PublicHiding.quantumView_le`는 두 커밋 비트에 대한 수신자·참조계의 최종 결합 상태 사이의 추적 거리를 모든 수신자에 공통인 오차 함수로 제한한다.

결합성 증명에서 `NativePublicSecurity.PublicRound.estimatesAt`는 같은 공개 문맥 분포와 양자 기록기를 사용해 목표 해시 충돌, OWF 역상 및 기록 손실의 세 추정을 도출한다. `CompilerTarget`은 키를 받기 전에 무작위 목록 위치를 정한다. `NativeTrialCoupling`은 반사 후 실제로 읽은 개봉을 정지한 루트 시행과 비교한다. 반사 전의 반대 비트 개봉은 수락 부분공간에 존재하면 충분하다. `NativeIHMixedReplay`는 문맥별로 달라질 수 있는 초기 상태와 측정 연산을 CHV 실험의 평균 기록 분포와 연결한다.

해시 키를 넣는 시점은 `V19PreKeyExecution.uniform_preKey_law`로 확인한다. 선택한 복사본이 키를 보내기 직전까지 공개 기록과 송신자의 비공개 상태는 그 키와 독립이다. 다른 복사본들의 난수, 선택된 복사본의 분기 비트와 트리 난수를 함께 보존해도 이 등식이 성립한다. 기초 해시가 균일 공개 비트열을 인덱스로 쓰면 `V19PublicKey.Index.stages`는 받은 공개 인덱스와 시프트를 이어 붙여 같은 비트열을 보낸다. 일반적인 `KeyWire.law`는 비트열을 해석한 뒤의 분포만 지정한다.

첫 번째 분기에서 `V19OpeningReadout.Row.squared_share_gap_le_native_collision`은 다이제스트가 미리 지정한 목표와 일치하는 공개 기록 하나를 다룬다. 선택한 성분을 측정하기 전후의 실제 수락 확률 차이를 $\Delta$, 원래 검증을 통과한 질량을 $m$, 해당 기록의 네이티브 목표 충돌 검사가 성공할 확률을 $p$라 하면 $4\Delta^2\le m p$이다. 개봉에서 읽은 비트는 그 복사본이 속한 성분의 비트이다. 전체 커밋 비트는 성분 비트들의 XOR이다. 두 번째 분기는 `NativeTerminalTrial.Comparison.bound`가 담당한다. 무작위 분기를 강제한 실행에서 저장된 목록과 반사 뒤의 측정 결과가 실제 기록기와 일치하면, 목록에 없는 문자열이 나온 최초 시행의 확률로 이 분기의 질량을 제한한다. `NativeTerminalTrial.Comparison.ofStaged`는 키를 받기 전과 받은 뒤의 측정 분포가 만족해야 할 등식을 명시한다.

`V19SourceExtraction`은 OWF 출력의 원래 폭과 IH 라벨의 패딩 폭을 구분한다. 지문과 역상 실험은 원래 출력을 사용하고, 라벨은 프로토콜이 전송하는 폭으로 0을 채운 뒤 계산한다. `V19SourceTerminal.readoutOfPrepared`는 실제로 측정한 증인에서 지문과 목표 태그를 읽는다.

`V19BindingSemantics.not_collapseBinding`은 송신자 모형에 어떤 제약이 필요한지 보여 준다. 완전한 정확성과 통계적 은닉성 때문에 충분히 큰 길이마다 두 비트로 모두 열리는 기록이 존재한다. 임의의 상태족을 허용하면 각 길이에서 이런 기록과 두 개봉을 미리 골라 구별 격차 $1/2$의 실험을 만들 수 있다. 원고의 계산 가정은 공격자가 정직한 수신자와 상호작용하며 상태를 준비하는 하나의 균일 QPT 회로에 적용된다. [고정 모형에서의 결속성](V19FixedExecution.lean)은 프로그램이 만드는 실제 상호작용을 사용한다.

`NativeSenderOpening.test_state_reachable`는 정직한 수신자와 상호작용하는 유한 양자 회로에서 개봉 직전 상태를 만든다. 상태 행렬의 0이 아닌 각 원소에는 실제로 도달한 공개 기록이 있다. `V19SenderPreKey.uniform_preKey_law`는 이 회로의 측정 뒤 상태와 제어 정보까지 보존한 채 키의 독립성을 증명한다. `V19SenderKey.header_key`는 수락된 경로의 헤더에서 해석한 키를 해당 수신자 테이프의 비트열과 연결한다. `V19SenderCollision.squared_selected_gap_le_collision`은 미리 지정한 목표와 일치하는 첫 분기들의 구별 격차에 같은 부등식을 적용한다. 각 기록에는 원래의 도달 확률을 곱한다. `V19SourceBudget.ofProgramScheduled`는 실제 소스 라벨 폭과 버킷 상계가 만드는 감축 손실에서 지문 길이와 역다항 성공 확률 하한을 구한다. 이 결과로 공격자 회로족의 균일성이나 감축의 실행 시간이 따라오지는 않는다.

`V19InstrumentReflection.sender_collision`은 구별자가 실제로 쓰는 가역 구현을 고정한다. 초기화된 보조 레지스터에서 그 구현이 구별자의 Kraus 연산을 재현하면, 반사 뒤에 읽은 비트열로 계산한 네이티브 충돌 확률이 첫 분기의 부등식에 그대로 들어간다. 같은 수락 확률을 내는 여러 구현도 반사 뒤에는 서로 다른 비트열을 낼 수 있어, 입력 상태의 밀도 행렬과 실제 구현을 함께 사용한다. `V19SenderStages.recorded_game`에서는 목록 위치를 키보다 먼저 고르되, 후속 상호작용은 그 위치를 보지 않는다. `CompilerTarget.HybridTests.ofOpeningAndTerminalSigned`는 기록기가 구별 점수를 개선하는 단계까지 포함해 실제 추측 확률의 변화를 부호와 함께 합한다.

`V19RecordedCopy.sampled_gap`은 키를 받기 전에 복사본과 목록 위치를 뽑는 충돌 실험을 두 번째 분기의 강제 실행과 같은 기록기에서 비교한다. 첫 번째 분기의 충돌 확률에는 목록 길이 `W`가 한 번 곱해진다. 두 번째 분기에서 목록에 없는 문자열을 얻을 확률은 원래 실행에서 강제 실행의 정확히 절반이다. `V19RecordedSecond.forced_fresh`는 그 문자열이 실제 수신자 키로 공개 다이제스트에 해시되고 해당 실행에서 기록한 목록에는 없음을 보인다.

`V19PendingPrefix.replay_native`는 앞선 측정으로 달라진 상태 $\Sigma_i$에서, 해당 복사본의 키를 새로 받아도 대화 기록·비공개 목록·양자 상태의 결합 분포가 보존됨을 증명한다. `V19PendingCollision.pending_collision`은 키를 받기 전에 목록 위치를 정한 공격을 이 분포에서 실행한다. `V19PendingSelection.experiment_sum`은 이진 난수로 반복 위치를 고르는 단일 충돌 실험의 확률을 각 반복의 확률 합과 연결한다.

`V19FrozenBound.stopped_bound`는 한 공개 임계값에서 기록한 실제 공유 비트의 구별 격차를 제한한다. 각 실행에서 최초 적중이 한 번만 일어나므로 모든 반복의 검증 질량 합은 1 이하이다. 전체에서 최초 적중 시행을 빼면 남는 격차의 절댓값은 반복 횟수 $s$에 대해 $2^{-s-1}$ 이하이다. `V19ForcedCertificate.forced_success_le`는 두 번째 분기의 기여를 같은 상태에서 분기를 고정하고 실제 개봉 및 반사를 수행해 목록에 없는 단어를 읽을 확률로 제한한다.

`V19ComponentTransfer.ordinaryStopped`는 각 반복에서 기록하기 전과 후에 원래 송신자의 나머지 회로를 실행하여 측정에 따른 추측 확률의 변화를 계산한다. 이 변화의 합을 두 배 하면 원래 실험과 기록된 실험의 부호 있는 격차 차이가 된다. `V19OperationalBound.total_bound`는 각 공유 비트의 상계를 실제 송신자 개봉 테스트의 격차에 적용한다. `V19PublicCollision.public_bound`는 공개 임계값, 반복과 목록 위치를 모두 키 공개 전에 정하는 하나의 충돌 실험에 대해 상계를 준다.

`V19SourceClock.boundary_lt_preKey`는 실제 일정에서 소스 기록 시점인 잎의 커밋 종료가 공개 마스크 송신보다 앞선다는 점을 보인다. `V19RawSource.capture_raw`는 이 시점의 기록을 원시 소스 측정과 연결하며, 전달할 상태가 없으면 송신 전에 중단한다. `V19RawSource.physical_handoff`는 분석의 heavy 집합을 없애도 원시 로그와 조건부 상태의 결합분포가 같음을 보인다. `V19RawSource.observe`는 분석에 필요한 후보를 이 로그에서 복원한다. `V19OrderedSuffix.replay_to_mask`는 측정 뒤 상태에서 마스크 송신 직전까지 실제 교환을 이어 간다. 루트 기록은 이미 송신한 마스크와 그 직후 상태, 원시 소스 로그를 사용하며 키 응답 전에 작동한다. `V19OrderedCollision.experiment_eq_physical`은 같은 마스크에 도전 키를 답한 최초 적중 실행의 충돌 법칙을 증명한다. `V19RawSource.physical_bound`는 소스 중단을 포함하는 이 기록 실행에서 하나의 네이티브 키 도전으로 원래 공개 실험의 격차를 제한한다. 이 상계에는 원래 가중치로 측정한 강제 분기의 새 단어 성공 확률과 두 기록의 부호 있는 추측 손실이 들어간다. 실행의 일치와 비용에 관한 증명은 [기록기](V19RecordProofFull.lean), [응답 프로그램](V19ConstructProofResponses.lean), [전체 실행](V19CampaignProofEndpoint.lean)에서 결합한다.

`V19ReadInstrument.terminal_branch_success`는 두 번째 분기의 반사가 성공할 때 원시 단어와 함께 남는 출력 상태를 직사각형 Kraus 게이트로 계산한다. 실패까지 포함한 정사각형 표현은 같은 판독 효과를 가지며, 반사 출력 좌표를 Kraus 라벨에 넣고 시스템을 고정 기저 상태로 되돌린다. `V19TrialDilation.native_postMask_atom`은 이 표현을 마스크 뒤의 실제 송신 교환에 합성하고, `V19UnfilteredTrial.physicalRead_eq_readAt_filter`는 목록 검사가 마지막 고전 보고에만 영향을 줌을 보인다. `V19ResampledTrial.experiment`는 마스크까지의 상태를 보존한 채 키와 후속 교환의 난수를 다시 뽑아도 강제 분기의 판독 분포가 같음을 증명한다.

`V19TerminalWorkspace.native_path_recovery`는 고정한 네이티브 경로에서 가역 확장의 작업공간으로 옮겨 둔 단말 출력을 복원한다. `V19RetainedWorkspace.cycles_preserve_blank`는 각 회차가 지정된 슬롯에서만 판독하고 역연산하여 미사용 슬롯을 모든 조건부 이력에서 초기 상태로 남김을 보인다. `V19RetainedWorkspace.terminal_word_trace`는 다른 슬롯과 참조계가 얽힌 경우에도 초기화된 슬롯에서 네이티브 판독의 원래 확률을 얻는다. `V19NativeCoverage.physical_bound`는 강제 분기의 성공률을 후보 수와 후보 집합 밖의 단어가 나올 확률로 제어하고, `V19GuessEffect.guessingInstrument_law`는 실제 추측 확률에 대응하는 이진 측정의 법칙을 증명한다.

`V19TrialWitness.raw_checked`는 0이 아닌 원시 단어의 Kraus 행렬 원소에서 반사 전후의 유효한 개봉을 읽는다. `V19TrialWitness.checked_source_preimage`는 그 개봉의 소스 잎을 원래 함수의 역상과 공개된 첫 트리의 같은 경로에 연결한다. `V19LocalRootLoss.stopped_score`는 마스크별 루트 추측 손실을 정지한 각 분기의 정규화 전 상태로 표현한다. `V19NativeGuessRepair.native_test_compression`은 같은 추측 효과를 CMSZ 값 추정에 쓰는 초기화된 두 사영 테스트에 연결한다.

`V19SampledWitness.sample_word`와 `sample_valid`는 새 수신자 테이프로 실행한 시행의 단어 분포와 실제 개봉 증인을 연결한다. `V19SourceGuessEffect.recorded_sourceEffect_atom`은 소스 컷에서 중단을 포함한 추측 확률을 Born 효과로 표현한다. `V19FreshParent.guarded_preRootLaw`는 소스 측정 뒤 부모 노드의 수신자 난수를 독립적으로 뽑아도 원래 마스크, 소스 기록 및 중단의 결합분포가 보존됨을 보인다. `V19WorkspaceContinuation.repair_marginal`은 지정된 작업공간의 복구를 나머지 레지스터를 보존한 상태에서 계산한다. `V19PublicRecordingBound.public_bound`는 주어진 국소 복구 비용과 후보 집합 밖의 성공 확률을 실제 마스크의 도달 확률로 평균한 공개 격차 상계를 준다. `V19RepairProofEndpoint.estimates`가 CMSZ 값 추정의 실패율과 복구로 생기는 점수 변화의 상계를 제공한다. 다항 시간 회로 생성에 대해서는 [평균 실행 비교](V19CampaignProofEndpoint.lean)를 참조한다.

삼각형 IH의 고정 집합에 대한 평균과 두 출력 확률은 `V19TriangularTwo.fixedSet`에서 증명한다. 첫 단계에서는 소스 실행이 끝난 시점의 공개 기록과 송신자의 조건부 상태를 고정한다. 소스마다 임의의 인덱스를 두 개까지 고르면 `V19RootCandidateMean.fixed_unmasked_lt`는 후위 순회를 마친 루트 후보 수의 기댓값이 25 미만임을 보인다. `fixed_masked_le`는 송신자가 뒤에서 마스크를 선택하는 경우까지 포함해 32로 상계한다. 실제 소스 기록기를 사용할 때는 `V19RecordedRootMean.planCharge_le`가 후보 수에 따른 손실을 $25/W$로 제한한다.

두 번째 단계의 기준은 ACK에서 검증된 첫 개봉이다. `V19SecondAllSupport.event_at_ack`는 그 시점의 양자 상태에서 수신자의 나머지 난수를 뽑고, 동일한 두 번째 기록에서 서로 다른 유효 출력을 두 개 이상 열 수 있는 나쁜 첫 개봉 사건을 원고의 $\varepsilon_{\rm fin}$으로 상계한다. 루트 후보를 셀 때에는 각 부모에서 첫 개봉으로 정한 $v+1$개 자식만 제한한다. `V19SecondRateAsymptotic.eventually_native`는 원고가 사용하는 루트 폭에서 이 상계의 점근적 감소율을 준다. `V19SecondPhysicalMiss.thresholdFailure_le`는 반사 측정을 포함하는 실제 시행에도 같은 확률 상계를 적용한다. 이 상계에 포함된 무거운 소스의 누락 확률, 목표 해시 충돌 및 기록기 복구 비용을 [최종 결속성 증명](V19Complete.lean)에 연결했다.

`V19HeavyCapturedCut.heavyMiss_eq`는 같은 소스 측정에서 얻은 기록과 사후 상태를 사용해 누락된 소스의 수를 계산한다. 여러 소스에서 개봉을 놓치면 모두 센다. `V19HeavyBindingBound.public_bound`는 소스별 인덱스와 함수값을 읽는 분포가 일치할 때 두 결합성 오차 항에 같은 상계 $\bar r r/T+T p_{\mathrm{pair}}$를 적용한다. 여기서 $p_{\mathrm{pair}}$는 실제 공개 기록에 따라 평균한 두 정지점 실험의 성공 확률이며, 중단한 실행도 분모에 포함한다.

`V19HeavyPreparation.forward_law`는 부모 라운드, 마스크 발송, 정지한 루트 기록기와 반사 시행을 한 번 실행하는 유한 차원 유니터리를 구성한다. 초기화된 작업 공간에서 최종 출력을 읽으면 같은 보고서에서 얻은 모든 소스의 인덱스와 역상의 결합분포가 재현된다. 회로 입력은 공개 기록, 송신자 제어와 양자 상태다. 이 유니터리를 반복 기록기의 공통 작업 공간에 배치하고 각 복구 이후의 상태를 대응시켜야 `V19HeavyReadout.Readout`을 전체 실행에서 충족한다. `V19HeavySourceInversion.inverse_success`는 표적별 추출기가 검증된 무거운 역상을 반환하는 확률을 원래 함수의 역상 찾기 확률에 연결한다. [추정과 복구 비용](V19RepairProofEndpoint.lean)과 [회로 생성](V19CampaignProofEndpoint.lean)이 이 증명을 보완한다.

`V19WireComposition.native_compact`와 `compact_native`는 연속한 IH 작업의 공개 기록과 조건부 비공개 상태를 보존한다. `V19CompactCopies`는 각 복사본의 첫 IH, 마스크, 키, 다이제스트, 분기 선택, 첫 개봉과 선택된 둘째 단계까지 복원한다. `V19CompactGraph.falseRuns_eq`는 같은 증명자가 압축된 간선별 기록을 읽고 적응적으로 응답했을 때 거짓 명제의 반복 수락 확률이 기존의 실행과 같음을 보인다. `V19CompactCompleteness.checkRepeated_sampleRun`은 간선마다 독립인 테이프를 뽑고 공정한 도전 비트를 쓰는 정직한 실행의 수락 확률이 1임을 증명한다.

`V19PublicTheorem.mainClaim`의 `build`에는 외부 목표 충돌 저항 해시 감축과 키 생성기의 비트 표현, 정직한 알고리즘의 실행 비용, 각 균일 공격자에 대한 두 감축 프로그램의 구성과 실행·비용 대응이 들어간다. `V19HonestTapeCost.tape_bits_le`는 각 길이에서 정직한 송신자와 수신자가 사용하는 난수 테이프의 크기를 제한한다. 기초 해시의 입력 길이와 원래 함수의 출력 길이가 다항식으로 제한되면 `V19HonestTapeCost.protocolPolynomial`이 시뮬레이터의 비용 분석에 쓰이는 송신자 난수 비트 수와 교환 횟수의 합에 대한 다항 상계를 제공한다. 모든 메시지의 처리 시간과 양자 감축 회로의 게이트 수는 별도로 검증해야 한다. 실행 모형을 지정할 필요성은 `ModelAdequacy.sender_interface_counterexample`에서 확인할 수 있다. 현재 인터페이스에는 항상 거부하는 프로토콜만 효율적이라고 선언할 수 있는 모형도 들어간다. 그런 모형에서는 OWF를 주어도 완전한 정확성을 가진 효율적 커밋먼트가 존재할 수 없다. [원래 명제의 구체화](V19FixedExecution.lean)는 고정된 실행 모형을 사용한다.

`TreeArgument.lean`의 `OwfCommit.TreeArgument.commitment`는 원고 정리 1.1의 구체적인 조건부 증명이다. `TwoPhaseCommitment.Schedule`에서 두 단계 트리 커밋먼트의 메시지와 개봉 검사를 만들고, `SharedCommitment`에서 공유 비트의 XOR와 순차 반복을 실행한다. `TreeArgument.mainClaim`은 효율적으로 계산할 수 있고 출력 길이가 다항식으로 제한된 함수족마다 이 자료를 공급하면 `OwfCommit.MainClaim`을 도출한다.

`TreeArgument.argument`는 같은 커밋먼트를 그래프의 모든 간선에 사용해 정리 1.2의 통계적 영지식 논증을 얻는다. `CertifiedArgument`의 결합을 통해 정직한 반복 실행의 완전성, 거짓 입력과 증명자 메모리를 함께 생성하는 실험의 건전성, 임의의 보조 상태와 참조계에 대한 통계적 영지식, 정직한 당사자와 시뮬레이터의 최악 경우 다항 시간 상계를 얻는다. 검증자마다 하나의 컴파일 결과가 모든 참인 입력과 증인에 대해 동작한다.

`MainClaim`은 각 함수족이 균일 양자 역상 공격자에 대해 일방향이면, 고전 메시지로 실행하는 효율적인 비트 커밋먼트가 존재하고 그 프로토콜이 완전한 정확성, 통계적 은닉성 및 collapse-binding을 동시에 만족한다는 명제이다. 역상 실험은 무작위 입력을 고르고, 공격자가 같은 함수값을 갖는 임의의 원상을 반환하면 성공으로 판정한다. 통계적 은닉의 오차 함수는 모든 수신자에 공통이다. Collapse-binding에서는 한 공격자가 모든 보안 매개변수에서 같은 프로그램을 사용해야 한다. Lean의 길이는 0부터 시작하므로 원고의 유한한 예외 길이용 직접 전송 분기를 길이 0까지 연장할 수 있다.

`RecorderArgument.mainClaim`과 `RecorderArgument.argument`는 같은 결론을 실제 소스 기록기와 루트 기록기의 연산으로부터 도출한다. 아래의 기록기 부분에서 이 버전에 필요한 국소 전제를 설명한다.

## 증명을 읽는 순서

| 파일 | 확인할 내용 |
| --- | --- |
| `PostQuantumOWF.lean`, `CommitmentGames.lean` | OWF 역상 성공 확률, 정직한 프로토콜 실행, 수신자 상태 사이의 trace distance, 유효성 검사 뒤 개봉 비트만 측정하는 두 실험 |
| `HonestOpening.lean`, `DecodedShares.lean` | 개별 검증식에서 정직한 개봉의 수락을 도출하는 과정, 수락된 wire에서 읽은 공유 비트들의 XOR |
| `SourceBucket.lean`, `OverlapBound.lean`, `OverlapInduction.lean` | 함수의 실제 원상 수에서 출발하여 일곱 독립 입력을 갖는 노드의 이항 누적분포를 계산하고 트리 깊이에 따라 겹침 확률을 증폭하는 단계 |
| `OpeningMeasurement.lean`, `XorHybrid.lean`, `ShareMeasurement.lean` | 같은 비트의 witness 사이의 coherence 보존, 전체 구별 이점과 공유 비트별 하이브리드 합의 행렬 항등식 |
| `ReflectionBound.lean`, `CompilerBound.lean` | 투영된 두 상태의 Born 확률과 반사 후 반대 비트로의 전이 확률, 정지한 실행별 부등식을 합산하는 단계 |
| `TerminalWitness.lean`, `HeavyTransfer.lean`, `SourceExtraction.lean` | 종단 실험에서 목표 쪽 witness를 읽는 순서, 실제 읽은 witness의 분할, 균일 해시 목표를 OWF 역상 도전으로 바꿀 때의 분포 계산, CHV 추출률과 fingerprint 충돌 상계에서 역상 확률 하한을 얻는 단계 |
| `FingerprintBound.lean` | 개봉 준비 뒤 뽑는 독립 해시에서 light 값이 같은 버킷의 heavy 값과 충돌하는 확률의 상계 |
| `ChildTuples.lean`, `CausalCandidateCount.lean`, `InternalCandidateCount.lean` | 부모의 도전 전에 고정한 자식 후보에서 허용되는 튜플을 센다. 각 잎의 후보가 두 개 이하인 경우부터 시작해, 일곱 자식을 가진 노드의 조건부 기댓값을 깊이에 따라 귀납하고 루트에서 별도의 해시 길이를 적용한다. |
| `SecondPhaseRawCut.lean` | 해시 폭이 0인 경우를 포함해 light 잎의 전체 후보를 세고, 임계식을 만족하지 않는 자식 중 공개 순서상 처음 $v+1$개를 고정한다. 조건부 후보 수와 HNORV 상계로 서로 다른 두 루트 출력의 확률을 제한하고, 첫 개봉과 균일 정지 시점에 대해 평균한다. `StoppedCut.toLeafOpeningCover`에서 이 상계로 `insufficient`를 채운다. |
| `SourceRecordCounting.lean`, `LeafOpeningCoverage.lean` | 각 잎의 첫 기록과 다른 인덱스가 나온 시행 쌍을 세어 잎의 누락 확률을 제한한다. 노드별 검사를 통과한 개봉이 잎 후보로부터 정해진 임계값을 만족하면 루트 후보에 포함됨을 트리 귀납으로 증명한다. |
| `RecordingCoverage.lean`, `RootRepairBudget.lean`, `RecordingBudget.lean` | 균일한 정지 시점의 첫 출현 확률을 구하고, 후보인 결과와 실패에서 일치하는 두 상태 복구 절차의 점수 차이를 후보 밖 결과의 확률로 제한한 뒤 전체 시행에 합산한다. |
| `ExponentialHiding.lean`, `HidingBound.lean`, `GapAsymptotics.lean`, `BindingBound.lean` | 지수적으로 작은 오차의 다항 반복, 무한히 많은 길이에서 고정된 역다항 이점을 얻는 단계, 목표 충돌 확률이 negligible일 때 기록 오차를 포함한 구별 이점이 그 역다항 하한보다 작아지는 부등식 |
| `MainTheorem.lean` | 위 정리들을 결합하여 양방향 중 한 부호와 단일 공격자를 고정하고 OWF 가정과의 모순을 얻는 마지막 감축 |
| `InteractiveHashing.lean` | 삼각형 형태의 도전 메시지, 응답과 비공개 인덱스에서 입력을 복원하는 알고리즘, 고정된 도전에서의 균일성, 개별 노드의 정직한 개봉 검증 |
| `IHHiding.lean` | 앞선 응답을 보고 다음 유효한 도전을 고르는 수신자에 대해, $m$비트를 공개한 뒤 조건부 충돌확률의 제곱근을 평균한 값이 최대 $2^{m/2}$배가 된다는 HNORV 보조정리 6.9의 부등식을 증명한다. [HNORV 원문 29쪽](https://people.seas.harvard.edu/~salil/research/SHcommit-nov07.pdf#page=29) |
| `MaskHiding.lean`, `NativeMask.lean` | 균일 입력과 독립적인 공개 마스크 키를 사용할 때, 입력이 해시 출력보다 $g$비트 길면 두 마스킹 비트의 분포 사이 통계적 거리가 $2^{-g/2}$ 이하임을 증명한다. 각 고정 키에서 원고의 블록 해시가 실제로 출력하는 비트열에도 같은 상계가 적용된다. |
| `TwoPhaseCommitment.lean`, `TwoPhaseReplay.lean`, `PacketExpectation.lean`, `SharedHiding.lean` | 두 단계 메시지와 개봉 검사를 직렬화한다. 실제 복사본의 응답 분기를 각각 계산하고, 원래 실행 질량을 유지한 채 한 복사본의 은닉 상계를 공유 비트와 순차 반복 전체로 확장한다. |
| `TranscriptDistance.lean`, `ClassicalInteraction.lean`, `ReceiverSimulation.lean` | 공개 대화 기록이 주어졌을 때 동일한 조건부 양자 상태가 남는다는 성질을 정직한 송신자와 수신자의 양자 연산으로부터 도출한다. 공개 기록을 포함한 두 최종 상태의 trace distance는 기록 분포의 통계적 거리와 같다. |
| `ShiftedTargetHash.lean`, `NativeTargetHash.lean` | 블록들에 공통 무작위 XOR 시프트를 적용한 실제 해시 게임의 성공 확률을 기초 해시 게임의 성공 확률로 제한하고, 다항 손실 뒤에도 하나의 균일 감축을 사용할 수 있음을 증명 |
| `ClassicalMessageTheorem.lean`, `NativeCommitmentTheorem.lean` | 고전 대화 기록의 은닉 상계, 기초 해시 감축 및 프로토콜별 자료로부터 양자 수신자에 대한 정리 1.1의 결론을 도출 |
| `ModelAdequacy.lean` | 인터페이스가 모든 프로토콜에서 비트를 드러내는 두 직교 상태를 반환하도록 허용하면, 그 인터페이스에서는 통계적 은닉을 만족하는 프로토콜이 존재할 수 없음을 증명 |

## 문자열 커밋먼트

[`V19Theorems.strings`](V19Theorems.lean)는 원고의 `cor:strings`에 대응한다. 보안 매개변수 $n$에서 공개 길이 $m(n)$의 비트들을 차례대로 커밋한다. 각 위치에서 정직한 쪽은 난수 테이프를 새로 뽑는다. 상대방은 이전 대화와 사적 양자 메모리를 유지할 수 있다.

1. [공개 길이 조건](V19StringModel.lean)인 `Generated m`은 입력 $1^n0$에서 $1^{m(n)}$을 계산하는 다항 시간 프로그램 하나의 존재를 뜻한다. 이로부터 [다항 길이 상계](V19StringDecay.lean)가 따른다. [`efficient`](V19StringCosts.lean)는 각 위치에서 송신, 응답, 개봉, 검증 기계를 호출하는 데 드는 시간, 라운드 수, 양측 난수와 부호화한 기록 길이를 합산한다.
2. [정확성 정리](V19StringOpening.lean)는 모든 위치의 개봉이 모든 정직한 난수 선택에서 함께 수락됨을 증명한다. 빈 문자열에서는 검사할 위치가 없다.
3. [은닉성 정리](V19StringHiding.lean)는 앞선 기록에 따라 다음 양자 연산을 고르는 수신자도 다룬다. 수신자의 메모리와 참조계의 조건부 상태는 같은 기록에서 일치한다. 따라서 중단 기록까지 포함한 두 뷰의 추적거리를 기록에 대한 한 검사의 편향으로 표현한다. 한 위치씩 바꾸면 이 거리는 $m(n)\varepsilon(n)$ 이하이다. 여기서 $\varepsilon(n)$은 단일 비트의 은닉 오차다. 은닉성만 보일 때는 $m$의 다항 상계면 충분하다.
4. [`Test.challengeState`](V19StringOpening.lean)는 먼저 전체 개봉을 검증하고, 수락한 부분에서 메시지 문자열만 측정할지 결정한다. 문자열이 같은 두 항 사이의 중첩은 개봉 증인이 달라도 보존한다. 거절은 수락확률에 0을 더하므로 수락 조건으로 다시 정규화하지 않는다.
5. [`Uniform`](V19StringModel.lean)은 고전 제어와 양자 메모리를 지닌 송신자에 대해 유한 명령의 생성과 크기만 제한한다. [`compile`](V19StringCompile.lean)이 모든 $n$에서 공통으로 쓸 유한 프로그램 쌍 $B$를 만든다. 선택한 위치에서 실제 수신자를 쓰고 나머지 위치의 상호작용은 내부에서 실행한다. [`realized_gap`](V19StringTotal.lean)이 이 실행의 수락확률을 계산한다.

자연수 계수 다항식으로 길이를 정하면 [`polynomial_length`](V19StringSecurity.lean)가 길이를 생성하는 기계를 제공한다. 단항식 $a n^k$에는 [거듭제곱과 곱셈](V19RoutineProofMul.lean)을 쓰고, 다항식의 합에는 [덧셈](V19RoutineProofJoin.lean)을 쓴다. 따라서 $n^2+3n+1$ 같은 길이에는 [`polynomial_strings`](V19Theorems.lean)를 바로 적용할 수 있다. 다항식으로 상계된 임의의 수열은 이 명제와 범위가 다르다.

위치를 균일한 비트로 뽑기 위해 $p(n)=2^{\lceil\log_2(m(n)+1)\rceil}$개까지 자리를 늘린다. 실제 위치에서는 앞선 비트들만 측정한 경우와 현재 비트까지 측정한 경우의 차이를 쓴다. [부호를 유지해 합하면](V19StringAverage.lean) 중간 항이 지워지고 패딩 자리는 0을 기여한다. [`reduction`](V19StringSecurity.lean)의 등식은 다음과 같다.

$$
\Delta_{\mathrm{bit}}(B,n)
=\frac{\Delta_{\mathrm{str}}(A,n)}{p(n)},\qquad
m(n)+1\le p(n)\le 2(m(n)+1).
$$

길이가 3이면 네 자리에서 뽑는다. 처음 세 자리는 각각 첫째, 둘째, 셋째 비트를 추가로 측정할 때의 차이를 준다. 넷째 자리는 차이가 0이다. 길이가 0이면 한 자리뿐이고 그 자리의 차이가 0이다. 평균을 낸 뒤 절댓값을 취한다. [`restore`](V19StringDecay.lean)는 다항식으로 제한된 $p(n)$을 다시 곱해도 무시 가능성이 유지됨을 보인다. 이 결론은 순차 실행과 전체 문자열의 개봉을 대상으로 한다.

## 비트 커밋먼트에서 통계적 영지식으로

[`V19Theorems.argument`](V19Theorems.lean)는 각 NP 관계마다 증인을 보존하는 환원기와 [논증의 전체 결론](V19TrafficArgument.lean)을 준다. 같은 환원기를 사용한 확장이 [`V19Retained.Argument`](V19RetainedOutput.lean)이다. 거짓 문장과 증명자 상태를 함께 생성하는 프로그램이 정해지면 건전성은 그 생성과 상호작용에 대한 평균을 제한한다. 영지식은 검증자를 고정하고 나면 한 시뮬레이터가 모든 유효한 증인과 보조 상태에 공통으로 동작한다. 무시 가능한 오차를 선택할 때 문장 길이에 대한 다항 상계를 먼저 고정한다.

검증자의 최종 메모리를 $D$, 참조계를 $E$라고 하자. [`readouts`](V19RetainedOutput.lean)는 같은 오차가 $D$에 임의의 출력 채널을 적용한 뒤에도 유효함을 보인다. 참조계에는 항등 연산을 적용한다. [`record_entry`](V19RetainedFields.lean)는 메모리에 저장한 값이 같은 두 기저 원소 사이의 중첩을 그대로 유지하면서 그 값을 별도 고전 레지스터에 기록한다. 서로 다른 값에 걸친 중첩이 이미 없는 상태에서는 [`discard_record`](V19RetainedFields.lean)에 따라 사본을 버리면 원래 결합 상태를 얻는다. 실제 상태와 모의 상태가 모두 이 조건을 만족하면 [`classical_distance`](V19RetainedOutput.lean)에 의해 사본을 붙이기 전후의 추적거리가 같다. 이 설명은 검증자가 보관한 고전 메시지에 적용된다. 저장하지 않은 과거 메시지를 사후에 재구성한다는 주장은 포함하지 않는다.

| 파일 | 검증한 내용 |
| --- | --- |
| `HamiltonianProtocol.lean`, `ArgumentReduction.lean` | 도전 0에서는 재명명한 그래프의 모든 간선을, 도전 1에서는 제시된 순환의 간선을 실제 비트 커밋먼트 검증기로 검사한다. 증인 순서를 옮겨 얻은 순환은 모든 정직한 반복에서 검사를 통과한다. 거짓 그래프에서 두 응답이 모두 수락되면 같은 기록에서 0과 1로 열린 간선이 존재한다. |
| `GraphWire.lean`, `WireSoundness.lean` | 검증기는 순열과 개봉을 비트열에서 읽는다. 도전 0은 사전식 간선 순서로 $\binom h2$개의 개봉을 읽고, 도전 1은 같은 순서의 표시 비트와 선택된 간선의 개봉을 읽는다. 유효한 순환의 개봉은 정확히 $h$개이다. 인코딩의 역함수, 여분 비트와 잘못된 순열의 거부, 임의의 수락된 비트열 두 개에서 충돌 간선을 찾는 정리를 제공한다. |
| `ProverInstruments.lean`, `SelectedWire.lean`, `ProverResponseLaw.lean` | 중단을 포함한 선택 전 실행의 분포를 계산하고, 응답 회로의 초기화된 블록과 출력 라벨에서 실제 비트열 응답의 분포를 도출한다. 거짓 입력과 생성된 양자 메모리의 상관관계가 유지된다. |
| `ResponseMeasurement.lean`, `RecordedConflict.lean`, `CircuitSoundness.lean` | 응답 레지스터의 Born 수락 질량에서 두 도전의 수락 투영을 구성한다. 간선 측정 하이브리드와 제어 개봉 실험을 연결하고, 관측된 공개 기록으로 제출 상태와 공격 분기를 정한다. 라벨을 보존하는 채널을 통해 실제 collapse-binding 개봉 실험과 점수를 연결한다. |
| `ChallengeSoundness.lean`, `NativeWireSoundness.lean`, `SequentialSoundness.lean` | 간선별 충돌 질량과 하나의 균일 개봉 공격으로 한 라운드 수락 확률의 $1/2$ 초과분을 제한한다. 선택한 라운드의 수락 확률을 $p^\star$, 반복 전체의 수락 확률을 $s_k$라 하면 $2p^\star-1=s_k-2^{-k}$이다. $k=\max(1,\lceil\log_2 n\rceil^2)$에서 거짓 입력의 수락 확률이 negligible이다. |
| `PermutationDecoder.lean`, `HonestChallenge.lean`, `MatrixSessionHybrid.lean`, `MatrixGuess.lean` | 유한 비트 테이프에서 순열을 계산하고 $t$회 뒤 중단하는 표본추출의 오차를 $2^{-t}$로 제한한다. 순환 간선의 개봉 테이프를 고정한 채 그 밖의 커밋 비트를 한 세션씩 바꾼다. 균일 순열을 쓴 비교 실험에서 증인 순환을 재명명한 분포와 공개 꼭짓점 수만으로 만든 순환의 분포가 일치한다. |
| `TranscriptInstrument.lean`, `RewindCircuit.lean`, `VerifiedSimulation.lean` | 적응적인 대화와 실제 응답 비트열에서 추측 일치 분기의 Kraus 채널을 구성한다. 도전 일치 위상, 역실행, 초기 작업 공간 위상, 재실행으로 이루어진 회로의 출력을 순수화한 입력에 대한 Born 식과 연결한다. 일치 확률의 오차가 $\delta$이면 두 위상 변환의 출력 상태와 일치 분기 상태의 두 배 사이 trace norm은 $6\delta$ 이하이다. [Matsumoto의 두 위상 변환](https://arxiv.org/abs/quant-ph/0602186) |
| `RepeatedChannels.lean`, `SequentialVerifier.lean`, `SampledHonest.lean` | 실제 정직한 실행은 라운드마다 최대 $n$회의 거부 표본추출로 뽑은 하나의 순열을 두 도전 응답에 함께 사용한다. 균일 순열과의 국소 오차는 $2^{-n}$ 이하이다. 같은 양자 상태에서 시작하는 인접 라운드 하이브리드와 후속 채널을 통해 전체 오차를 $k2^{-n}$ 이하로 제한하고, 같은 시뮬레이터를 실제 정직한 실행과 비교한다. |
| `StatementRegister.lean`, `CompiledViews.lean`, `SourceSimulator.lean` | 원래 공개 입력을 그래프 입력과 함께 보존하고, 증인 변환은 정직한 실행에 사용한다. 읽기 채널과 참조계에 대한 항등 연산을 명시하여 두 실행의 출력식을 도출한다. 공개 입력 크기의 각 다항 상계에서 모든 참인 입력·증인·보조 상태에 공통인 negligible 오차를 얻고, 원래 입력의 환원과 레지스터 처리 비용을 합산한다. |
| `ProtocolCost.lean`, `GuessCircuitCost.lean`, `SimulatorCost.lean`, `CertifiedArgument.lean` | $k$번 반복의 커밋먼트 수 $k\binom h2$와 시뮬레이터의 순방향·역방향 게이트 열을 계산한다. 공급된 기본 연산과 게이트 생성의 비용 상계로 정직한 실행 및 시뮬레이터의 다항 시간 상계를 얻고 보안 결론과 결합한다. |

## 보조정리에서 사용하는 전제

`TreeHypotheses.goodTree`는 모든 반복에 공통인 하나의 좋은 공개 임계값과 각 반복의 `TreePhaseBounds`를 받는다. `first`는 첫 단계가 끝난 공개 기록과 비공개 루트 출력의 결합 분포를 같은 기록에 독립 균일 출력을 붙인 분포와 비교해 거리 $\varepsilon$을 상계로 둔다. `second`는 첫 개봉 검사를 통과한 분기에서 임의의 $[0,1]$값 검사가 만드는 두 비트의 점수 차이를 원래 실행 확률로 가중해 $2\varepsilon$으로 제한한다. 가중치에는 첫 단계와 키·분기·확인 메시지의 선택이 포함된다.

마스크 오차는 실제 비트 마스킹 해시의 2-보편성과 블록 해시의 입력·출력 폭에서 도출한다. `TwoPhaseReplay.classicalTranscriptBound`와 `TreeHypotheses.copyBound`는 압축 차이가 $g$비트일 때 한 복사본의 전체 대화에 대해 $4\varepsilon+2^{-g/2}$를 얻고, `SharedHiding`이 이를 전체 프로토콜로 확장한다. 기존 `NativeConstruction` 인터페이스는 전체 고전 대화의 은닉 상계를 `transcriptBound`로 직접 받는다.

앞선 인터페이스에서는 기초 해시의 Rompel–Song 감축과 공격자·부호·역다항 하한에 따른 `BindingEstimates`로 collapse-binding을 표현했다. 이 자료는 실제 기록·반사 실행, CHV 추출, CMSZ 상태 복구의 국소 보장을 연결한다. `SecondPhaseRawCut`은 조건부 HNORV 상계와 같은 마스크로 반대 비트를 검증하는 두 개봉을 받아, 성공한 시행에서 heavy 잎의 임계식이 실패하는 확률을 제한한다. 이전 인터페이스에서 요구하는 증거의 한 예다. [현재 결론](V19Theorems.lean)은 실제 실행을 고정해 얻는다.

소스 기록기는 시행마다 소스와 지문 시드를 뽑고 이전 측정 결과를 보관한다. `SourceStopExecution`은 이 로그에서 정지 직전까지의 목록을 복원하고, 미리 고른 두 위치에서 같은 소스를 사용한 실험의 성공 확률을 계산한다. 루트 기록기의 중간 시행은 문자열과 실패 여부만 측정한다. `RecorderMarginals`는 전체 문자열 기록을 먼저 뽑고 각 위치의 여는 정보를 조건부로 붙여, 원래 기록의 확률과 마지막 한 번의 세부 측정 분포를 함께 복원한다. `RecorderFirstOccurrence`는 실제 정지 위치의 새 문자열이 앞선 목록에 없을 확률을 첫 출현 확률과 연결한다. 후보 목록의 크기는 루트 대화가 끝난 직후의 분포에서 계산한다. 이후 시행과 분석용 개봉을 모두 합하면 그 시점의 원래 가중치가 복원된다. 중단과 실패에도 원래 확률을 준다.

`RecorderArgument.Bounds.recording`은 이 결과로 잎의 누락 상계와 루트 목록의 누락 확률을 구성한다. `SourceRepairCost`와 `RecorderRepairCost`는 도달 확률이 양수인 시점의 CMSZ 비용을 정지 위치까지 합산한다. `Wiring`은 두 프로그램이 같은 준비 연산의 출력 라벨을 읽는다는 회로 대응과, 다음 시행에 할당한 보조 레지스터의 배치를 받는다. `RecorderCommonProbe`는 소스 추정 실패와 중단을 포함해 두 실행을 비교한다. `RecorderFreshWorkspace`는 사용한 레지스터를 새 레지스터와 교환하면 참조계와의 상관관계가 보존되고 다음 추정이 초기화된 상태에서 시작함을 증명한다. 실제 레지스터와 비용의 대응은 [기록기 구현](V19RecordProofFull.lean)에서 얻는다.

`Construction`에는 실제 트리에서 얻은 조건부 IH 실험 및 개봉 검증식, 공격자별 컴파일러, CHV 추출과 기초 해시 감축이 필요하다. 추출 가정에 쓰는 성공 확률은 두 위치를 강제한 소스 실험에서 직접 읽는다. 목표 선택 전 상태와 개봉 회로를 결합한 유한 역상 instrument는 `V19InverterInstrument.challenge`이다. `V19InverterGateError.CopyCompilation.averageCode`는 선택된 복사본의 역산 측정을 등록된 기계의 기저 측정에 연결한다. 초기 상태에서 출발해 게이트별 채널 오차와 출력 판독 오차를 더한 뒤 균일 OWF 입력과 유효한 테이프에 대해 평균을 낸다. 주 정리는 판독을 포함한 게이트 수가 $(n+1)^k$ 이하일 때 게이트별 오차 $(n+1)^{-(t+k)}$에서 전체 오차 $(n+1)^{-t}$를 도출한다. 구체적인 회로의 실행 및 평균 비교는 [기계의 실행 정리](V19CampaignProofEndpoint.lean)가 담당한다.

수신자는 유한 차원 개인 메모리와 참조계의 임의의 초기 결합 상태에서 시작하며, 공개 이력마다 양자 instrument로 답하거나 중단할 수 있다. 공개 중단을 표현하는 고정 길이 규약에서는 중단 원인이 된 메시지를 공개 기록에 보존하고, 그 뒤의 정직한 송신을 빈 문자열로 채운다. [송신자 모형](V19FixedExecution.lean)과 [OWF 기계](V19UniformInverter.lean)를 고정해 실행을 해석한다.

정리 1.2의 `DirectedHamiltonian.reduction`은 방향 그래프의 해밀턴 순환 증인을 무방향 그래프의 순환 증인으로 변환한다. 변환된 그래프의 임의의 순환으로부터 원래 그래프의 순환을 얻는 역방향도 증명한다. [일반 NP 관계로부터의 환원](V19NPReduction.lean)은 유한 기계로 구현된 `Compiler`를 구성하고, 여기서 `BinaryCompiler`를 얻는다. `HonestArgumentCost.v19`는 실제 테이프 길이, 그래프 연산 수와 커밋먼트 기본 연산의 비용 상계를 조합한다.

건전성 증명에서 `V19NPGenerator`는 생성기의 측정 결과와 조건부 양자 상태의 결합분포를 계산한다. 생성기가 출력하는 문장의 길이 상계에서 거짓 입력의 모든 간선을 담는 다항 크기 추첨 범위가 나온다. `V19NPResponseRegisters.openingCircuit`은 같은 증명자의 두 응답 회로에서 두 개봉과 검증에 필요한 레지스터를 구성한다. `V19NPGraphPreparation.preparation_state`는 전체 응답에 개봉 연산을 적용한 밀도행렬이 건전성 증명의 검사 상태와 정확히 같음을 보인다. 간선 하나를 미리 선택하여 외부 수신자와 실행한 각 경로의 조건부 상태로도 같은 행렬을 얻는다(`V19NPExternalPreparation.atEdge_selected`). 두 검사의 성공 확률을 빼면 같은 비트에 해당하는 원소가 상쇄된다. 정직한 대체 실행에서는 서로 다른 비트 사이의 원소도 0이다. `V19NPChosenAttack.entries`는 남은 각 원소를 실제 수신자와 상호작용하는 송신자 회로에서 계산한다. 송신자는 선택된 간선의 공개 대화와 자신의 측정 결과를 보관하고 이후 간선들을 실행한 뒤, 같은 양자 메모리에서 개봉한다. `V19NPNativeCompiler.attacker`는 간선 선택까지 포함한 유한 송신자다. `V19NPStreamWire.uniform_law`는 생성기의 양자 레지스터에서 선행 라운드, 선택한 간선에서의 외부 통신, 후속 간선들을 순서대로 실행했을 때의 결합분포를 준다. `V19NPStreamMixture.guardedPreparedDensity_uniform`는 같은 레지스터에서 공개 슬롯을 뽑은 뒤 얻는 개봉 상태를 고정 슬롯별 기댓값으로 표현한다.

두 응답 사이에서 기저를 바꾸는 게이트는 입력 열과 응답 열을 교환하는 반사다. `V19NPResponseOracle.responseGate_of_unitary`는 증명자의 응답 회로, 레지스터 교환, 응답 회로의 역연산을 차례로 적용해 이 반사를 구현한다. `V19NPRegisteredOpening.gap_eq`에서는 송신자가 선택한 간선 번호와 실제로 관측한 고전 대화 기록에 따라 공통 출력 레지스터에서 개봉한다. 이 송신자의 두 수락 확률의 차이는 원고의 건전성 감축에서 계산한 기댓값과 같다. `V19NPBinarySender.circuit`은 간선 번호, 고전 기록, 해당 기록 안의 좌표를 하나의 이진 출력 레지스터에 배치한다. 사용하지 않는 주소를 측정하면 거부한다. 두 개봉 분기의 판독은 회전 후의 투영 측정이다. `V19NPStreamFailure.projectiveCircuit`은 원래 응답 회로에서 실패한 결과와 후속 통신에서 중단된 결과를 직교한 거부 레지스터에 모은다. 이 구성은 개봉 준비 전체의 누락 연산자에 행렬 제곱근을 취할 필요를 없애며, 비트 측정 전후의 두 점수를 각각 보존한다. 원래 증명자의 실행에서 도달하는 기록에 대해서만 응답 작업공간의 상계가 필요하다. `V19NPEncodedProgram`은 원래 통신의 메시지 길이, 메모리 크기, 고전 제어 정보의 길이로 그 기록을 나타내는 비트 수를 제한한다. `V19NativeSenderEncoding.Encoding.gap`은 등록된 프로그램에서 송신·개봉·측정 연산이 대응하면 최종 수락 확률 차이도 보존됨을 증명한다.

시뮬레이터에서는 `V19SZKForwardBackend.Canonical.toForward`가 원래 테이프에 대한 순방향 코드의 각 단계를 더 큰 이진 작업 레지스터에 옮긴다. 초기화된 부분공간에서는 원래 명령이 작용하고, 나머지 부분공간에서는 항등 연산이 작용한다. 확장된 명령을 하나로 세면 순방향 명령 수는 같다. 지정한 게이트 집합에 대해 `V19SZKPhysicalForward.Realization.backend`는 실제로 쓰이는 순방향 명령과 위상 명령의 교체 코드를 설치한다. 각 교체의 길이와 생성 비용에서 전체 다항 시간 상계를 도출한다. 이 정리의 교체 코드는 원래 명령과 정확히 같은 연산을 구현해야 한다. 일치 분기와 빈 작업공간의 위상은 `V19SZKPhaseBackend`가 정확한 다이애딕 위상 회전을 지원하는 모형에서 구현한다.

시뮬레이션의 `VerifiedSimulation.NativePrograms`는 검증자의 메시지 측정과 응답 및 중단 처리기를 제공한다. `V19SZKSimulatorDilation`은 추측 비트, 난수 테이프와 Kraus 인덱스를 같은 작업 공간에 두고, 외부 참조계와 얽힌 입력에서도 측정 결과와 잔류 상태를 복원한다. `V19SZKSimulatorBackend.PrimitiveSynthesis.backend`는 각 단계의 게이트 구현과 자원 상계로부터 전체 시뮬레이터와 다항 시간 상계를 도출한다.

`CertifiedArgument.exists_argument`는 위 구성을 각 함수족에 공급했을 때의 존재 정리이다. 입력 레지스터의 기본 비용 모형은 `SourceSimulator.registerClock`이다. 공개 입력 비트마다 두 비트를 쓰고 종료 비트 하나를 덧붙이는 회로가 원래 정의한 등거리 매장을 구현함을 보이고, 각 큐비트의 할당, X 게이트, 반환을 센다. 여기에 공개 그래프 환원과 그래프 시뮬레이터의 실행 시간을 더한다. 다른 기계의 실제 실행 시간을 쓰려면 `SourceSimulator.WrapperClock`으로 그 시간과 비용 합계의 관계를 주면 된다.
