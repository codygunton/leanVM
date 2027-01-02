import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Args
import ProverAsm.Model.Bus.Balance.Bytecode
import ProverAsm.Heavy

/-!
# The entry of `prove_balance`, at the call

`Joined`: the cut of `CommitReturned`, and the state at the call (`AtBus`) that the run comes to from it. Of these follow `balanceCall_at`, the callee's precondition, and `busCall_at`, the cut of the rows (`BusCall`).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows ProverAsm.Bus.X64.BodyKit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Model.Bus.Balance
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Commit.X64.Keep (ksAt_same dataBlocks)
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads VecOk)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (Placement)

/-! ## Less of a list of regions -/

section
variable [Kraken.Labels] {σ : RtState} {m : MachineData} {S T : Nat} {sc : Scratches} {rs rs' ts ts' : List (BitVec 64 × Nat)}

theorem ro_mono (h : RegionsRo σ m S rs ts) (h1 : rs'.Sublist rs) (h2 : ∀ r ∈ ts', r ∈ ts) : RegionsRo σ m S rs' ts' :=
  ⟨⟨fun r hr ↦ h.1.1 r (h1.subset hr), h.1.2.sublist h1⟩, fun t ht ↦ h.2.1 t (h2 t ht), fun t ht r hr ↦ h.2.2 t (h2 t ht) r (h1.subset hr)⟩

omit [Kraken.Labels] in
theorem scratch_mono (h : ScratchPre T sc rs) (h1 : ∀ r ∈ rs', r ∈ rs) : ScratchPre T sc rs' := fun q hq ⟨r, hr, hx⟩ ↦ h q hq ⟨r, h1 r hr, hx⟩

theorem panic_mono (h : PanicFree S rs m) (h1 : ∀ r ∈ rs', r ∈ rs) : PanicFree S rs' m := ⟨h.1, fun q hq ⟨r, hr, hx⟩ ↦ h.2 q hq ⟨r, h1 r hr, hx⟩⟩

end

theorem fr_xf (mx m : MachineData) (o : Nat) : fr (atEntry mx m) o = xf mx o := rfl

theorem ws_word {m0 : MachineData} {d : DataMem} {ws : List (Nat × Nat)} {o v : Nat} (h : Ws m0 d ws) (hm : (o, v) ∈ ws) : WordAt d (fr m0 o) 8 v := by
  have := h (o, v) hm
  exact this

/-- The bytes of the call's inputs: the owners' `Vec`s and the `Layout` in the frame, the held blocks that are not the transcript's, and the bytecode. -/
def Inp (mx : MachineData) (own heap : List (BitVec 64 × Nat)) (bytes : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ((∃ i < 2888, (1264 ≤ i ∧ i < 1336 ∨ 1896 ≤ i ∧ i < 2104) ∧ p = xf mx i) ∨ ∃ c ∈ own, c ∉ heap ∧ InRange c.1 c.2 p) ∨ InRange bytes n p

/-- **The cut at 3748 and the state at the call**, in one run: `own0`, `st0` are the cut's, `own`, `st` the call's. -/
structure Joined [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (offS : Nat) (sc : Scratches) (ebl kbl : List HeapBlock) (mx : MachineData)
    (W : Witness) (z : List E × E) (ps : ProverAsm.Model.Transcript.ProverState) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (own0 : List (BitVec 64 × Nat)) (t : PsArgs) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64)
    (columns layout : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs) (program bytes : BitVec 64) (st0 : MachineState) (pl po pi bP bQ bC : BitVec 64) (bo bi : Nat → BitVec 64) (sl sp q0 q1 q2 : BitVec 64) (σ1 : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  from_ : CommitReturned cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own0 t q stack bufs zb columns layout L program bytes st0
  cut0 : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ' T' pool' wp' sc' own0 0 st0.data
  given : CommitReads mx own0 columns layout W q stack st0.data.dmem pl po pi bP bQ bC bo bi
  at_ : AtBus rt S σ' T' pool' wp' tb cell sc' own0 own0 (atEntry mx st0.data) sc'.lines own0 st0.data.dmem st0 cd (sliceOf W q bo (outLen W) bi (inLen W)) sl sp q0 q1 q2 bP bQ bC bytes W.layout.bytecode.length σ1 own st
  aligned : MallocAligned 3360 sl ∧ q0.toNat % 8 = 0 ∧ q1.toNat % 8 = 0 ∧ q2.toNat % 8 = 0

section
variable [Host] {cd : Nat} {x : ProverAsm.Statement.Input} {rt : Runtime} {S : Nat} {σ : RtState} {cold : Option Nat} {T : Nat} {pool wp tb cell : BitVec 64} {offS : Nat} {sc : Scratches} {ebl kbl : List HeapBlock} {mx : MachineData}
  {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} {σ' : RtState} {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches} {own0 : List (BitVec 64 × Nat)} {t : PsArgs} {q : BitVec 64} {stack : List K} {bufs : DataBufs} {zb : BitVec 64}
  {columns layout : List (BitVec 64 × Nat)} {L : ProverAsm.Model.Layout.LayoutRs} {program bytes : BitVec 64} {st0 : MachineState} {pl po pi bP bQ bC : BitVec 64} {bo bi : Nat → BitVec 64} {sl sp q0 q1 q2 : BitVec 64} {σ1 : RtState} {own : List (BitVec 64 × Nat)} {st : MachineState}

variable (J : Joined cd x rt S σ cold T pool wp tb cell offS sc ebl kbl mx W z ps σ' T' pool' wp' sc' own0 t q stack bufs zb columns layout L program bytes st0 pl po pi bP bQ bC bo bi sl sp q0 q1 q2 σ1 own st)
include J

namespace Joined

/-- **The cut at the call.** -/
theorem cut : Cut rt S σ cold T pool wp tb cell offS sc ebl kbl mx σ1 T' pool' wp' sc' own 8 st.data := J.cut0.next (δ' := 8) J.at_.made.now.kept

theorem honest : ∃ (prog : LeanIsaProgram) (input : PublicInput) (e : LeanVM.Semantics.Execution prog), witness? prog input e = some W :=
  let ⟨⟨_, _, hW⟩, _⟩ := J.from_.start; ⟨_, _, _, hW⟩

/-- A held block of the cut is held, with its bytes. -/
theorem old {c : BitVec 64 × Nat} (hc : c ∈ own0) : c ∈ own ∧ ∀ p, InRange c.1 c.2 p → st.data.dmem.get? p = st0.data.dmem.get? p :=
  ⟨J.at_.made.now.mem c (List.mem_append_right _ hc), fun p hp ↦ J.at_.made.now.blocks c hc p hp⟩

theorem new {c : BitVec 64 × Nat} (hc : c ∈ colXs sl sp q0 q1 q2) : c ∈ own ∧ c ∉ own0 :=
  ⟨J.at_.made.now.mem c (List.mem_append_left _ hc), fun h ↦ (List.nodup_append.mp J.at_.made.now.nd).2.2 c hc c h rfl⟩

/-- A word of the frame that the stretch does not write. -/
theorem frame {o n : Nat} (hc : clear runL o n = true) (ho : o + n ≤ 2888) : ∀ i < n, st.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) = st0.data.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun _ hi ↦ J.at_.made.now.frame.byte hc ho hi

theorem fword {o v : Nat} (h : WordAt st0.data.dmem (xf mx o) 8 v) (hc : clear runL o 8 = true) (ho : o + 8 ≤ 2888) : WordAt st.data.dmem (xf mx o) 8 v := h.of_agree (J.frame hc ho)

theorem word {o v : Nat} (h : (o, v) ∈ argWs (atEntry mx st0.data) sl sp bytes W.layout.bytecode.length ++ colWs sl sp q0 q1 q2) : WordAt st.data.dmem (xf mx o) 8 v := by
  rw [← fr_xf mx st0.data]
  exact ws_word J.at_.made.ws h

theorem rsp : rspOf st.data = xf mx 0 - BitVec.ofNat 64 8 := J.cut.kept.rsp

theorem base : off (rspOf st.data) 8 = xf mx 0 := by
  unfold off
  rw [J.rsp, BitVec.sub_add_cancel]

/-- The arguments on the stack. -/
theorem args : stackArg st.data 1 = 49 ∧ stackArg st.data 2 = sl.toNat ∧ stackArg st.data 3 = 210 ∧ stackArg st.data 4 = bytes.toNat ∧ stackArg st.data 5 = W.layout.bytecode.length ∧ stackArg st.data 6 = (xf mx 1264).toNat ∧ stackArg st.data 7 = sp.toNat ∧ stackArg st.data 8 = (xf mx 960).toNat := by
  have h : ∀ k o v, (o, v) ∈ argWs (atEntry mx st0.data) sl sp bytes W.layout.bytecode.length → 8 * k = o + 8 → stackArg st.data k = v := fun k o v hm e ↦ arg_word J.rsp (J.word (List.mem_append_left _ hm)) e
  exact ⟨h 1 0 _ (by simp) rfl, h 2 8 _ (by simp) rfl, h 3 16 _ (by simp) rfl, h 4 24 _ (by simp) rfl, h 5 32 _ (by simp) rfl, h 6 40 _ (by rw [← fr_xf mx st0.data]; simp) rfl, h 7 48 _ (by simp) rfl, h 8 56 _ (by rw [← fr_xf mx st0.data]; simp) rfl⟩

/-- The transcript's blocks and the blocks that the opening takes are held since the cut; the `Layout`'s and the columns' blocks are none of them. -/
theorem heap_old : (∀ c ∈ t.heap.blocks, c ∈ own0) ∧ (∀ c ∈ columns ++ layout, c ∈ own0 ∧ c ∉ t.heap.blocks) ∧ ∀ c ∈ own0, c.1 = q ∨ c.1 = zb → c ∉ t.heap.blocks := by
  obtain ⟨-, -, -, -, t5⟩ := J.from_.transcript
  obtain ⟨h1, -, h3, h4⟩ := J.from_.held
  refine ⟨t5, fun c hc ↦ ⟨h1 c hc, fun h ↦ h4 c (List.mem_append_left _ (List.mem_append_left _ h)) hc⟩, fun c hc h hx ↦ ?_⟩
  exact (List.nodup_append.mp h3).2.2 c (List.mem_append_left _ hx) c (List.mem_filter.mpr ⟨hc, by simpa using h⟩) rfl

/-- The stack's block. -/
theorem stackBlock : ∃ c ∈ own0, c.1 = q ∧ 8 * stack.length ≤ c.2 := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  refine J.from_.commitment.2.2.1.resolve_left ?_
  have := J.from_.commitment.2.2.2.2.2.2.2
  have := (stack_pos hW).2
  omega

/-- A byte of the program stays, and is off all that the call writes. -/
theorem code {p : BitVec 64} (h : InRange program 152 p ∨ InRange bytes (8 * W.layout.bytecode.length) p) :
    st.data.dmem.get? p = st0.data.dmem.get? p ∧ Free S mx σ1 T' pool' wp' tb sc' own st.data.dmem p ∧ GotApart p 1 ∧ ¬ InRegions proveImageAll.fixed p ∧ ¬ (DispatchReads pool' wp' T' cell st.data.dmem p ∨ WorkerMem σ1 wp' T' sc'.tbs st.data.dmem p) := by
  obtain ⟨-, -, -, -, -, -, -, h7⟩ := J.from_.program
  obtain ⟨f1, f2, f3, f4⟩ := h7 p h
  have K := J.at_.made.now.kept
  obtain ⟨g1, g2⟩ := J.cut0.same_free (δ' := 8) K f1
  exact ⟨g1, g2, f2, f3, fun hx ↦ f4 (K.shared_back hx)⟩

theorem slw : sl.toNat + 3360 ≤ 2 ^ 64 ∧ sl ≠ 0 := by
  have h := own_live J.cut.start (J.new (c := (sl, 3360)) (by simp)).1
  exact ⟨h.2.1, h.2.2.1⟩

/-- **The inputs are in each memory with their bytes.** -/
theorem inputs_at {d : DataMem} (hd : ∀ p, Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length) p → d.get? p = st.data.dmem.get? p) :
    (busArgs W (sliceOf W q bo (outLen W) bi (inLen W)) (Inp mx own t.heap.blocks bytes (8 * W.layout.bytecode.length)) t).InputsAt st.data d := by
  obtain ⟨_, _, _, hW⟩ := J.honest
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := J.args
  obtain ⟨b1, b2, b3⟩ := J.heap_old
  obtain ⟨s1, s2, s3⟩ := sides_length hW
  have bl : ∀ {c : BitVec 64 × Nat}, c ∈ own → c ∉ t.heap.blocks → ∀ p, InRange c.1 c.2 p → d.get? p = st.data.dmem.get? p := fun hc hn p hp ↦ hd p (.inl (.inr ⟨_, hc, hn, hp⟩))
  have bl0 : ∀ {c : BitVec 64 × Nat}, c ∈ own0 → c ∉ t.heap.blocks → ∀ p, InRange c.1 c.2 p → d.get? p = st0.data.dmem.get? p := fun hc hn p hp ↦ (bl (J.old hc).1 hn p hp).trans ((J.old hc).2 p hp)
  have bn : ∀ {c : BitVec 64 × Nat}, c ∈ colXs sl sp q0 q1 q2 → ∀ p, InRange c.1 c.2 p → d.get? p = st.data.dmem.get? p := fun hc ↦ bl (J.new hc).1 fun h ↦ (J.new hc).2 (b1 _ h)
  have fr1 : ∀ i < 2888, (1264 ≤ i ∧ i < 1336 ∨ 1896 ≤ i ∧ i < 2104) → d.get? (xf mx i) = st.data.dmem.get? (xf mx i) := fun i hi h ↦ hd _ (.inl (.inl ⟨i, hi, h, rfl⟩))
  have back : ∀ p : BitVec 64, BitVec.ofNat 64 p.toNat = p := fun p ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨S1, S2, S3⟩ := J.given.at_ d fun p hp ↦ by
    rcases hp with hp | ⟨c, hc, hp⟩
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 208, p = xf mx (1896 + i) := ⟨(p - xf mx 1896).toNat, hp, by rw [xf_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      rw [fr1 _ (by omega) (by omega), xf_add]
      exact J.frame (o := 1896) (n := 208) (by decide) (by decide) i hi
    · exact bl0 (b2 c (List.mem_append_right _ hc)).1 (b2 c (List.mem_append_right _ hc)).2 p hp
  obtain ⟨cq, hcq, eq, hcn⟩ := J.stackBlock
  obtain ⟨⟨_, -, -, -, -, -, v0, v8⟩, hks⟩ := J.from_.commitment.2.1
  have hcols := cols_ok hW J.given J.from_.commitment.1 J.from_.commitment.2.2.2.2.2.2.2 hks v0 v8 (d' := d) (fun i hi ↦ bl0 hcq (b3 cq hcq (.inl eq)) _ (by rw [← eq]; exact inRange_lt' (by omega)))
    fun c hc p hp ↦ bl0 (b2 c (List.mem_append_left _ hc)).1 (b2 c (List.mem_append_left _ hc)).2 p hp
  obtain ⟨-, c0, c1, c2⟩ := J.aligned
  have mine := J.at_.made.mine
  have own_ : ∀ {p : BitVec 64} {o n : Nat}, (p, o, n) ∈ ownOs q0 q1 q2 → OwnL d p o n := fun {p o n} h ↦ by
    obtain ⟨m1, m2⟩ := mine _ h
    exact m2.keep (Nat.le_refl _) fun p hp ↦ bn m1 p hp
  have ne : ∀ {c : BitVec 64 × Nat}, c ∈ colXs sl sp q0 q1 q2 → c.1 ≠ 0 := fun hc ↦ (own_live J.cut.start (J.new hc).1).2.2.1
  unfold BalanceArgs.InputsAt
  rw [J.at_.rsi, J.at_.rdx, J.at_.rcx, J.at_.r8, J.at_.r9, a1, a2, a3, a4, a5, a6, a7, back, back, back, back]
  refine ⟨S1, s1.symm, S2, s2.symm, S3, s3.symm, cols_at ?_ J.slw.1 (colsL_length hW) hcols, (colsL_length hW).symm, ?_, rfl, ?_, ?_⟩
  · exact J.at_.slices.keep fun i hi ↦ bn (c := (sl, 3360)) (by simp) _ (inRange_lt' (by simp only; omega))
  · obtain ⟨-, -, -, -, k, -⟩ := J.from_.program
    refine ksAt_same k fun i hi ↦ ?_
    have hr : InRange bytes (8 * W.layout.bytecode.length) (bytes + BitVec.ofNat 64 i) := inRange_lt' hi
    exact (hd _ (.inr hr)).trans (J.code (.inr hr)).1
  · refine owners_at hW (q0 := q0) (q1 := q1) (q2 := q2) (fun {o v y} h e ↦ ?_) ⟨ne (c := (q0, 1416)) (by simp), ne (c := (q1, 1416)) (by simp), ne (c := (q2, 1176)) (by simp)⟩ ⟨c0, c1, c2⟩ (own_ (by simp)) (own_ (by simp)) (own_ (by simp))
    subst e
    have hy : y ≤ 64 := by
      have : ∀ w ∈ vecs1264 q0 q1 q2, w.1 ≤ 1328 := by simp
      have := this _ h
      simp only at this
      omega
    have h1 := J.word (o := 1264 + y) (v := v) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
    rw [← xf_add]
    exact h1.of_agree fun i hi ↦ by rw [← xf_add]; exact fr1 _ (by omega) (by omega)
  · exact spans_at (J.at_.spans.keep fun i hi ↦ bn (c := (sp, 96)) (by simp) _ (inRange_lt' (by simp only; omega)))

end Joined
end

#guard_axioms Joined.inputs_at

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
