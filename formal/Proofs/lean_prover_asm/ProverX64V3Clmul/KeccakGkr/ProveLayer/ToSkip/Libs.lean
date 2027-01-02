module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.EntrySkip
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
public import ProverX64V3Clmul.Mle.EvalPar.Named
public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Callees
public import ProverAsm.Contract.Prove.RunLibs
public import ProverAsm.Runtime.X64.HoleOff
public import ProverAsm.Contract.Prove.HoldCommit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.ESquare.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
import ProverAsm.Heavy

/-!
# What `prove_layer` needs of its callees, from the program and the C library (x86-64)

`ProductLib`, `SkipLib` and `PhaseLib` hold at each call that meets the row's entry, with the row's premises: the placed code, the contracts of the C library (`BusCalls`), the stack `layerStack`, and a library whose states have no
data in the hole (`HoleOff`).

`layer_to_skip`: with these premises alone, the run from the entry to the end of the skip rounds.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Bus ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 (proverDirs)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll FixedByte)
open ProverX64V3Clmul.KeccakGkr.Prove (Used)
open ProverAsm.Model.KeccakGkr.Stage (packLog)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack calleeStack closed_budget)
open ProverX64V3Clmul.Mle.FillTab (Disp stackFor levelBytes)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open Layer.MuAt (muFrame)
open Layer.Bind (bindStack f192Bytes)
open Layer.Buckets (partFrame)
open Skip (closure1Frame)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs LayerEntry layerStack)
open ProverAsm.Contract.Bus.Rows (BusCalls)

@[expose] public section

/-- The vtables of the jobs that `prove_layer` publishes: a part of the product polynomial, the skip sums, the first table, a fold of the table. -/
def layerVts : List Label :=
  [".Lanon.1c3fde9392cb6b7d548c96c127253740.7", ".Lanon.1c3fde9392cb6b7d548c96c127253740.2", ".Lanon.1c3fde9392cb6b7d548c96c127253740.8", ".Lanon.1c3fde9392cb6b7d548c96c127253740.9"]

end

public section

/-- A function of the prover, by its place in the lists. -/
theorem placed_in [Host] (h : ListPlaced) (a b : Nat) {dir : List (String × List Directive)} {l : String} {F : List Directive} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

/-- The code of the jobs that `prove_layer` publishes is placed. -/
theorem jobs_placed [Host] (h : ListPlaced) : ∃ ks, List.Forall₂ (fun F k ↦ Placed F k) Rows.layerJobCodes ks := by
  obtain ⟨k1, q1⟩ := placed_in h 6 30 rfl rfl
  obtain ⟨k2, q2⟩ := placed_in h 6 46 rfl rfl
  obtain ⟨k3, q3⟩ := placed_in h 6 36 rfl rfl
  obtain ⟨k4, q4⟩ := placed_in h 6 37 rfl rfl
  exact ⟨[k1, k2, k3, k4], .cons q1 (.cons q2 (.cons q3 (.cons q4 .nil)))⟩

variable [Host] {rt : Runtime} {S S0 Sw off d k : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData}

omit [Host] in
/-- **A call that returns to a state of a library without data in the hole leaves the hole alone.** -/
theorem holeKept_of [Kraken.Labels] (hO : HoleOff rt) {σ : RtState} {m m' : MachineData} (h : rt.Inv σ m'.dmem) : HoleKept m m' := fun p hp _ ↦ hO σ _ h p hp

/-- **`eq_table` returns or an allocation was refused**, for fewer than `2 ^ 56` threads. -/
theorem eqTable_at (hL : ListPlaced) (h : RuntimeContracts rt S0 Sw tb cell off) (hw : claimStack S0 ≤ Sw) {X : Disp} (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) (hT : X.T < 2 ^ 56) :
    EqTableAbort rt (calleeStack S0) X := fun S σ lines D r m hm ↦ by
  obtain ⟨-, -, -, -, h5, -, -, -, h9, -, h11, h12, -⟩ := contracts_up h.1 (Nat.le_refl S0)
  obtain ⟨_, p1⟩ := placed_in hL 3 24 rfl rfl
  obtain ⟨_, p2⟩ := placed_in hL 3 27 rfl rfl
  obtain ⟨_, p3⟩ := placed_in hL 3 26 rfl rfl
  obtain ⟨_, p4⟩ := placed_in hL 8 4 rfl rfl
  have hd := h.2.1 (claimStack S0) (closed_budget S0).2.2.1 hw
  refine (Mle.EvalPar.eqTable_named_libc p1 p2 p3 p4 h.1.1.1 h5 h9 h11 h12 hd htb hcell hoff S σ lines D r m hm).mono fun st ↦ Or.imp_right fun hs ↦ ?_
  cases hs.named hT with
  | lib mem at_ =>
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp mem
    exact .of_raw at_.1 at_.2
  | sub mem => exact absurd mem List.not_mem_nil
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem => exact absurd mem List.not_mem_nil

/-- **`add_scalar` leaves the hole alone**, or an allocation was refused. -/
theorem addScalar_at (hL : ListPlaced) (h : RuntimeContracts rt S0 Sw tb cell off) (hO : HoleOff rt) : AddScalarAt rt (S0 + 80) := fun σ sponge proof openings h' x hl m hm ↦ by
  obtain ⟨-, -, -, -, h5, -, h7, -⟩ := contracts_up h.1 (Nat.le_refl S0)
  obtain ⟨_, p1⟩ := placed_in hL 12 6 rfl rfl
  obtain ⟨_, p2⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, p3⟩ := placed_in hL 10 48 rfl rfl
  obtain ⟨_, p4⟩ := placed_in hL 10 14 rfl rfl
  refine (Layer.Bind.add_scalar_abort p1 p3 p4 (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec p2) h5 h7 (Nat.le_refl _) σ sponge proof openings h' x hl m hm).mono fun st ↦ Or.imp_left fun ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, e3, ?_⟩
  obtain ⟨σ', _, hr, -⟩ := e3
  exact holeKept_of hO hr.2.1

/-- **`bind` leaves the hole alone**, or an allocation was refused. -/
theorem bind_at (hL : ListPlaced) (h : RuntimeContracts rt S0 Sw tb cell off) (hO : HoleOff rt) : BindAt rt (S0 + 80) := fun σ b sponge proof openings h' cs pt hv hl hg m hm ↦ by
  obtain ⟨-, -, -, -, h5, -, h7, -⟩ := contracts_up h.1 (Nat.le_refl S0)
  obtain ⟨_, p0⟩ := placed_in hL 6 29 rfl rfl
  obtain ⟨_, p1⟩ := placed_in hL 12 6 rfl rfl
  obtain ⟨_, p2⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, p3⟩ := placed_in hL 10 48 rfl rfl
  obtain ⟨_, p4⟩ := placed_in hL 10 14 rfl rfl
  obtain ⟨_, p5⟩ := placed_in hL 3 14 rfl rfl
  obtain ⟨_, p6⟩ := placed_in hL 11 32 rfl rfl
  refine ((Layer.Bind.bind_of_placed p0 p1 p2 p3 p4 p5 p6 h5 h7 (Nat.le_refl _)).abort hl hg m hm).mono fun st ↦ Or.imp_left fun ⟨e1, e2, e3⟩ ↦ ⟨e1, e2, e3, ?_⟩
  obtain ⟨_, _, _, _, -, σ', _, _, hr, -⟩ := e3
  exact holeKept_of hO hr.2.1

omit [Host] in
/-- **The threads are fewer than `2 ^ 63 / 640`**, as the workers' array is in a live block. -/
theorem entry_threads [Kraken.Labels] (h : LayerEntry rt S tb cell off a d m0) : 640 * a.X.T < 2 ^ 63 :=
  Round.threads_room h.ready.1.2.2.2.2.2.2.1 fun b hb ↦ (h.pre.1.1.2.2.1.2.2 b hb).2.2.2.1

omit [Host] in
/-- **The vtables of the jobs do not wrap around**: the linked image has each whole. -/
theorem entry_vts [Kraken.Labels] (h : LayerEntry rt S tb cell off a d m0) : ∀ l ∈ layerVts, NoWrap (addrOf l) 48 := fun l hl ↦ by
  have hr : (l, 48) ∈ proveImageAll.reads := (by decide +kernel : ∀ l ∈ layerVts, (l, 48) ∈ proveImageAll.reads) l hl
  exact h.link.noWrap (addrOf l, 48) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hr, rfl⟩))))))

omit [Host] in
/-- **No byte that the program only reads is one that the pool or its threads use.** -/
theorem entry_free [Kraken.Labels] (h : LayerEntry rt S tb cell off a d m0) {q : BitVec 64} (hq : ProverAsm.Statement.TranscriptTier.InRegions proveImageAll.fixed q) : ¬Used a.X a.lines m0.dmem q := fun hu ↦ by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hX, -, hth⟩, -⟩ := h.pre
  obtain ⟨t1, t2, t3⟩ := h.thread
  have hth' := h.threads
  have hW : ¬a.X.W a.lines m0.dmem q := (h.image.2 q hq).2.2.2.2.2.2
  obtain ⟨r, hr, hin⟩ := hq
  have hpos : 0 < a.X.T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.ready.1.1
    exact h1
  have hc : ¬InRange a.X.cell 8 q := fun hx ↦ h.threads 0 hpos q (.inr (.inl (hX.cellE ▸ hx))) ⟨r, hr, hin⟩
  have hst : ∀ (l : Label) (n m : Nat), (l, m) ∈ proveImageAll.statics → n ≤ m → ¬InRange (addrOf l) n q :=
    fun l n m hm hn hx ↦ h.link.off r hr (addrOf l, m) (List.mem_map.mpr ⟨(l, m), hm, rfl⟩) q hin (Nat.lt_of_lt_of_le hx hn)
  rcases hu with h | ((h | h | h) | h | h) | ⟨i, hi, h⟩ | ⟨i, hi, ⟨hT, h1, h2, h3⟩ | h⟩ | ⟨hT, h⟩
  · exact hW h
  · exact hst topologyLabel _ 24 (by decide +kernel) (by decide) h
  · exact hst poolLabel _ 16 (by decide +kernel) (by decide) h
  · exact hst globalPanicCountLabel _ 8 (by decide +kernel) (by decide) h
  · exact hW (.inr (.inl h))
  · exact hc h
  · exact hth' i hi q (.inl (by rw [← t3]; exact h)) ⟨r, hr, hin⟩
  · have hr := ((hth hT).ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h1 hi
    rw [hr.2.2.1 h2] at h3
    exact hW (.inl ⟨hT, .inr (.inl (.inl ⟨i, h1, hi, .inl (by rw [← hX.thr]; exact h3)⟩))⟩)
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact hc (by rw [hX.cellE]; exact h)
    · exact hW (.inl ⟨by omega, .inr (.inr ⟨i, h1, hi, h⟩)⟩)
  · exact hW (.inl ⟨hT, .inr (.inl h)⟩)

omit [Host] in
/-- **What the jobs read of the linked file.** -/
theorem entry_jobFile [Kraken.Labels] (h : LayerEntry rt S tb cell off a d m0) : JobFile (a.call rt S m0) where
  free := fun _ hq ↦ entry_free h hq
  idx := h.index _ (by decide +kernel)
  vtN := entry_vts h _ (by decide)
  cellNw := h.ready.1.2.2.2.2.2.1

omit [Host] in
/-- **`__tls_get_addr` uses the thread's block**: the offset of `IN_TASK`'s index is `0`. -/
theorem entry_block [Kraken.Labels] (h : LayerEntry rt S tb cell off a d m0) : a.X.tb = tb := by
  have h1 := h.pre.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.tlsIdx.1
  have h2 := h.index inTaskTlsIndexLabel (by decide +kernel)
  have h0 : a.X.dtp = 0 := h1.2.symm.trans h2.2
  have h3 : a.X.tb + BitVec.ofNat 64 a.X.dtp + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := h.inTask
  rw [h0, show BitVec.ofNat 64 0 = (0#64) from rfl, BitVec.add_zero] at h3
  rw [← BitVec.add_sub_cancel a.X.tb (addrOf inTaskDtpoffLabel), h3, BitVec.add_sub_cancel]

/-- **From the entry to both cuts, with the row's premises**: `ProductCut` at `1239` and `SkipCut` at `3418`, or an allocation was refused. Besides the row's: no state of the library has data in the hole. -/
theorem layer_cuts (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed Rows.layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (h : LayerEntry rt S tb cell off a d m0)
    {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 1239) ∧ ∃ lines P sp pf pv σ', ProductCut rt S a d m0 lines P sp pf pv σ' st.data) s0 ∧
      Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 3418) ∧ ∃ lines P x sp pf pv σ', SkipCut rt S a d m0 lines P x sp pf pv σ' st.data ∧ P.point.toNat % 8 = 0) s0 := by
  have hL := hB.list
  have hC := hB.contracts
  have hw := hB.worker
  have he := h.entry hS
  have N := h.nums
  obtain ⟨t1, t2, t3⟩ := h.thread
  have hT := entry_threads h
  have hT' : a.X.T < 2 ^ 56 := by omega
  have hS' : 108664 + S0 ≤ S := hS
  have fits : ∀ {n}, n ≤ 34112 + S0 → Fits (a.call rt S m0) n := fun {n} hn ↦ by
    show n + 74552 ≤ S
    omega
  have hdS : ∀ {n}, n + 128 ≤ 34112 + S0 → n + drainFrame + 8 ≤ (a.call rt S m0).dc.S := fun hn ↦ he.fits (fits hn)
  have hP := N.high
  have e1 : partFrame = 10832 := rfl
  have e2 : closure1Frame = 33968 := rfl
  have e3 : muFrame = 432 := rfl
  have e4 : powersFrame = 160 := rfl
  have e5 : PolyEval.frameBytes = 6592 := rfl
  have e6 : calleeStack S0 = max S0 24 + 280 := rfl
  have e7 : claimStack S0 = max S0 24 + 152 := rfl
  have heqS : ∀ n ≤ 51, frameSize + stackFor n (calleeStack S0) ≤ 34112 + S0 := fun n hn ↦ by
    have e : frameSize = 64 := rfl
    have e' : levelBytes = 240 := rfl
    unfold stackFor
    have : n / 10 + 1 ≤ 6 := by omega
    have := Nat.mul_le_mul_left levelBytes this
    omega
  have hadd : addScalarStack (S0 + 80) ≤ 34112 + S0 - 48 := by
    unfold addScalarStack
    have : duplexStack ≤ 30000 := by decide
    omega
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -, h11, h12, -⟩ := contracts_up hC.1 (Nat.le_refl S0)
  obtain ⟨_, q1⟩ := placed_in hL 6 30 rfl rfl
  obtain ⟨_, q2⟩ := placed_in hL 6 46 rfl rfl
  obtain ⟨_, q3⟩ := placed_in hL 6 36 rfl rfl
  obtain ⟨_, q4⟩ := placed_in hL 6 37 rfl rfl
  obtain ⟨_, q5⟩ := placed_in hL 6 57 rfl rfl
  obtain ⟨_, q6⟩ := placed_in hL 3 26 rfl rfl
  obtain ⟨_, q7⟩ := placed_in hL 6 28 rfl rfl
  obtain ⟨_, q8⟩ := placed_in hL 6 26 rfl rfl
  obtain ⟨_, q9⟩ := placed_in hL 3 4 rfl rfl
  obtain ⟨_, r1⟩ := placed_in hL 12 2 rfl rfl
  obtain ⟨_, r2⟩ := placed_in hL 13 2 rfl rfl
  obtain ⟨_, r3⟩ := placed_in hL 13 3 rfl rfl
  obtain ⟨_, r4⟩ := placed_in hL 13 54 rfl rfl
  have hlone : LoneLib rt tb := by
    subst hb
    exact ProverAsm.Contract.Prove.EntryImage.loneLib_of_contracts hC.1 hB.df.bcmp
  have hole : ∀ σ m, RtAt rt σ m → HoleUnmapped m := fun σ m hm ↦ hO σ m hm.1
  have heq := eqTable_at (X := a.X) hL hC (by omega) (entry_block h) t2 t3 hT'
  have L : ProductLib (a.call rt S m0) (packLog a.steps) _ _ _ S0 (calleeStack S0) S0 (S0 + 80) (partFrame + max S0 16) (max S0 16) := {
    fill := q6
    lib := ⟨fits (by omega), h5, h6, h8, h9, h3, h1⟩
    eq := heq
    eqS := (closed_budget S0).2.2.2.2.2.1
    eqFits := fits (heqS _ (by omega))
    tls := by
      show TlsGetAddrSpec rt S0 a.X.tb
      rw [entry_block h]
      exact h11
    tlsFits := fits (by omega)
    plt := h12
    job := {
      code := q1
      layer := q5
      hole := hole
      room := Nat.le_refl _
      budget := by show rt.budget ≤ _; omega
      call := by omega
      stack := hdS (by omega)
      drain := by
        show DrainSpecMachine rt _ a.X.cell a.X.off
        rw [t2, t3]
        exact hC.2.1 _ (by omega) (by omega)
      lone := by
        show LoneLib rt (a.X.tbs 0)
        rw [t1]
        exact hlone }
    file := entry_jobFile h
    fillFits := fits (by omega)
    add := addScalar_at hL hC hO
    addFits := fits (by omega)
    jobs := ⟨_, _, _, q2, q3, q4⟩ }
  have L' : SkipLib (a.call rt S m0) (packLog a.steps) _ _ _ S0 (calleeStack S0) 48 176 := {
    muAt := q7
    polyEval := q8
    powers := q9
    memmove := h2
    duplex := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec r1
    square := ProverAsm.Bus.X64.LayoutTables.ESquare.esquare_spec r2 (Nat.le_refl _)
    squareFits := fits (by omega)
    mul := ProverAsm.Bus.X64.LayoutTables.EMul.emul_spec r4 (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec r3 (Nat.le_refl 48)) (Nat.le_refl _)
    mulFits := fits (by omega)
    muFits := fits (by omega)
    evalFits := fits (by omega)
    eqFits := fits (heqS _ (by omega))
    vt := entry_vts h _ (by decide) }
  have M : PhaseLib (a.call rt S m0) _ _ (closure1Frame + max S0 16) (max S0 16) := {
    job := {
      code := q2
      layer := q5
      hole := hole
      room := Nat.le_refl _
      budget := by show rt.budget ≤ _; omega
      call := by omega
      stack := hdS (by omega)
      drain := by
        show DrainSpecMachine rt _ a.X.cell a.X.off
        rw [t2, t3]
        exact hC.2.1 _ (by omega) (by omega)
      contracts := by
        show Contracts rt _ (a.X.tbs 0) a.X.cell a.X.off
        rw [t1, t2, t3]
        exact hC.contracts (by omega) (by omega) }
    jobs := ⟨_, _, _, q1, q3, q4⟩ }
  exact ⟨entry_productCut hp h he L hT h0 hpc, entry_skipCut hp h he L L' M (bind_at hL hC hO) (fits (by show 48 + addScalarStack (S0 + 80) ≤ _; omega)) hT h0 hpc⟩

/-- **From the entry to the end of the skip rounds, with the row's premises**: `SkipCut` at `3418`, or an allocation was refused. Besides the row's: no state of the library has data in the hole. -/
theorem layer_to_skip (hB : BusCalls rt S0 Sw tb cell off) (hO : HoleOff rt) (hp : Placed Rows.layerCode k) (hS : layerStack S0 ≤ S) (hb : rt.budget = S0) (h : LayerEntry rt S tb cell off a d m0)
    {s0 : MachineState} (h0 : s0.data = m0) (hpc : s0.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k s0 fun st ↦ st.pc = Host.addrOf (k + 3418) ∧ ∃ lines P x sp pf pv σ', SkipCut rt S a d m0 lines P x sp pf pv σ' st.data ∧ P.point.toNat % 8 = 0) s0 :=
  (layer_cuts hB hO hp hS hb h h0 hpc).2

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.eqTable_at
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.bind_at
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.entry_threads
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.entry_jobFile
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.layer_to_skip
