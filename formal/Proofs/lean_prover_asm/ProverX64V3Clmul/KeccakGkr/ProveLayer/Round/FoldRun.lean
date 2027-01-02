module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldJob
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToCut
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The fold's dispatch (x86-64)

- `FoldL`: what the code after the dispatch has of the state before it; `FoldL.congr`;
- `FoldedCut`: the state at `7231`: each slot with its sums and its buffer, and the new table's rows in the other half;
- `SlotCut.dispatch`: from `SlotCut` (`7094`) to `FoldedCut`, or a refused allocation of a job.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Callees
open ToRound
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt gotApart_one)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass hiding RowsAt
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover.KeccakGkr
open Row (lf LayerArgs LayerRefused layerJobAllocs)

set_option Elab.async false

@[expose] public section

/-- **What the code after the dispatch has of the state before it.** -/
structure FoldL [Kraken.Labels] (a : LayerArgs) (i : Nat) (m0 : MachineData) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (pw eb : BitVec 64) (m : MachineData) : Prop where
  held : RdHeld a m0 P h (nextSt x ch) (tw.bound ++ [ch]) tw padsW m
  next : FW m0 m 1504 (nextL tw.layout (tw.bound ++ [ch])).m ∧ FW m0 m 1512 (nextL tw.layout (tw.bound ++ [ch])).live ∧ FW m0 m 1520 (nextL tw.layout (tw.bound ++ [ch])).segments
  round : FW m0 m 384 (i + 2) ∧ FW m0 m 736 (i + 1)
  point : i + 2 ≤ a.claim.point.length → FW m0 m 256 (a.pb.1 + BitVec.ofNat 64 (24 * (i + 2))).toNat
  vec : FW m0 m 1528 (2 ^ (tw.bound.length + 1)) ∧ FW m0 m 1536 pw.toNat ∧ FW m0 m 1544 (2 ^ (tw.bound.length + 1))
  task : FW m0 m 1456 (min (nextL tw.layout (tw.bound ++ [ch])).m 4)
  dst : FW m0 m 1712 (nextL tw.layout (tw.bound ++ [ch])).m ∧ FW m0 m 1720 (nextL tw.layout (tw.bound ++ [ch])).live ∧ FW m0 m 1728 (nextL tw.layout (tw.bound ++ [ch])).segments
  eq : FW m0 m 1008 (2 ^ (taskPt a i tw ch).length) ∧ FW m0 m 1016 eb.toNat ∧ FW m0 m 1024 (2 ^ (taskPt a i tw ch).length)
  eqs : ∀ b < 2 ^ (taskPt a i tw ch).length, ElemAt m.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.drop (i + 2))).getD b 0)
  tasks : FW m0 m 192 (taskN tw ch)
  groups : FW m0 m 352 ((nextL tw.layout (tw.bound ++ [ch])).m / min (nextL tw.layout (tw.bound ++ [ch])).m 4)

/-- The frame's ranges that it speaks of. -/
abbrev flR : List (Nat × Nat) := heldR ++ [(1504, 1528), (384, 392), (736, 744), (256, 264), (1528, 1552), (1456, 1464), (1712, 1736), (1008, 1032), (192, 200), (352, 360)]

/-- The pass that the dispatch runs. -/
abbrev foldPM (a : LayerArgs) (i : Nat) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (d : DataMem) : PassModel := (foldSW a h x ch tw d).pass (foldSP a i x ch tw padsW)

/-- **The new table's rows**, of the model. -/
def newRows (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) : Array WRow :=
  Array.ofFn (n := (nextL tw.layout (tw.bound ++ [ch])).len) fun idx ↦
    foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]) (idx.val / (nextL tw.layout (tw.bound ++ [ch])).live) (idx.val % (nextL tw.layout (tw.bound ++ [ch])).live)

/-- The model's sums of the groups that the tasks made. -/
def foldSums (a : LayerArgs) (i : Nat) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) : SumsW :=
  mainSums (basisAt x.s) x.s (roundData a x.s) (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) (foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]))

/-- **A full slot**: the capacity, the address and the length of its buffer of `g` rows, then its sums `s`. -/
structure SlotFull (g : Nat) (sl : BitVec 64) (w : Nat) (b : BitVec 64) (s : SumsW) (d : DataMem) : Prop where
  cap : WordAt d (sl + BitVec.ofNat 64 (640 * w)) 8 (4800 * g)
  buf : WordAt d (sl + BitVec.ofNat 64 (640 * w + 8)) 8 b.toNat
  len : WordAt d (sl + BitVec.ofNat 64 (640 * w + 16)) 8 (4800 * g)
  sums : ∀ n < 72, WordAt d (sl + BitVec.ofNat 64 (640 * w + 24 + 8 * n)) 8 (s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9))

/-- Slot `w` is empty, or full with the sums `v w` and the buffer `bf w`. -/
def SlotIs (g : Nat) (sl : BitVec 64) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (w : Nat) (d : DataMem) : Prop :=
  (v w = none → WordAt d (sl + BitVec.ofNat 64 (640 * w)) 8 18446744073709551615) ∧ ∀ s, v w = some s → SlotFull g sl w (bf w) s d

/-- The buffers of the slots from `j` on. -/
def bufL (g : Nat) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (T j : Nat) : List Region := (List.range' j (T - j)).flatMap fun w ↦ if (v w).isSome then [(bf w, 38400 * g)] else []

/-- The sums that worker `w` left in its slot, if it had a claim. -/
def sumsOf (L : PassLay) (M : PassModel) (cs : List Claim) (w : Nat) : Option SumsW := if cs.filter (·.worker == w) = [] then none else some ((passSlot L M).val (cs.filter (·.worker == w)))

/-- **After the fold's dispatch** (`7231`): slot `w` is empty or has its sums `v w` and its buffer `bf w`, the sums add up to the model's, and the new table's rows are in the other half. The slots' number and
address are at `480` and `512`. Conditions not shown together. -/
structure FoldedCut [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb sl : BitVec 64) (v : Nat → Option SumsW) (bf : Nat → BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines (bufL (min (nextL tw.layout (tw.bound ++ [ch])).m 4) v bf a.X.T 0 ++ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) sp pf pv σ 16 m
  keep : FoldL a i m0 P h x ch tw padsW pw eb m
  slots : ∀ w < a.X.T, SlotIs (min (nextL tw.layout (tw.bound ++ [ch])).m 4) sl v bf w m.dmem
  total : combine xorS zeroSums a.X.T (fun w ↦ (v w).getD zeroSums) = foldSums a i x ch tw padsW
  rows : RowsAt m.dmem (half a (!h)).1 (newRows x ch tw padsW) (nextL tw.layout (tw.bound ++ [ch])).len
  vec : FW m0 m 480 a.X.T ∧ FW m0 m 512 sl.toNat
  r12 : reg m .r12 = BitVec.ofNat 64 (640 * a.X.T)
  r13 : reg m .r13 = BitVec.ofNat 64 a.X.T

end

public section

section
variable [Kraken.Labels] {a : LayerArgs} {i : Nat} {m0 m m' : MachineData} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {tw : TailStateW} {padsW : Array WRow} {pw eb : BitVec 64}

/-- It holds where the bytes it speaks of are the same. -/
theorem FoldL.congr (H : FoldL a i m0 P h x ch tw padsW pw eb m) (hd : Same (FrB m0 flR) m.dmem m'.dmem) (ho : Same (ObjB a P h tw) m.dmem m'.dmem) (hb : Same (InRange eb (24 * 2 ^ (taskPt a i tw ch).length)) m.dmem m'.dmem) :
    FoldL a i m0 P h x ch tw padsW pw eb m' := by
  have t : ∀ {o v : Nat}, inR flR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  exact ⟨H.held.to (fun q hq ↦ hd q (hq.mem fun _ h ↦ List.mem_append_left _ h)) ho, ⟨t (by decide) H.next.1, t (by decide) H.next.2.1, t (by decide) H.next.2.2⟩, ⟨t (by decide) H.round.1, t (by decide) H.round.2⟩,
    fun hi ↦ t (by decide) (H.point hi), ⟨t (by decide) H.vec.1, t (by decide) H.vec.2.1, t (by decide) H.vec.2.2⟩, t (by decide) H.task, ⟨t (by decide) H.dst.1, t (by decide) H.dst.2.1, t (by decide) H.dst.2.2⟩,
    ⟨t (by decide) H.eq.1, t (by decide) H.eq.2.1, t (by decide) H.eq.2.2⟩, elemsSame hb H.eqs fun u hu ↦ inRange_of_lt _ hu, t (by decide) H.tasks, t (by decide) H.groups⟩

end

section
variable [Host] {rt : Runtime} {k S S' Sj kF : Nat} {a : LayerArgs} {i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW}
  {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw eb sl : BitVec 64} {st : MachineState}

/-- The write's words are the model's. -/
theorem fold_row (hc : RdCore a i x base tw ts padsW pads) (hi : i < a.claim.point.length) {m : MachineData} {y : LayerState} {bd : List E} (hR : RdHeld a m0 P h y bd tw padsW m) {seg r j w : Nat}
    (hs : seg < (nextL tw.layout (tw.bound ++ [ch])).segments) (hr : r + j < (nextL tw.layout (tw.bound ++ [ch])).m) (hw : w < 4800) :
    (foldPM a i h x ch tw padsW m.dmem).wr seg r j w = foldWriteW (basisAt x.s) x.s tw.src tw.layout padsW (tw.bound ++ [ch]) seg (r + j) w := by
  refine foldRow_eq (hc.oldLay hi ch) (fun z hz w hw ↦ ?_) hs hr hw
  have := (hR.table.rows z hz).2 w hw
  rw [Prove.add_add_ofNat] at this
  show wordOf _ ((half a h).1 + BitVec.ofNat 64 (8 * (z * 4800 + w))) 8 = _
  rw [show 8 * (z * 4800 + w) = 38400 * z + 8 * w by omega]
  exact this.2

omit [Host] in
theorem sumsOf_total (L : PassLay) (M : PassModel) {cs : List Claim} (ht : Tiles M.T 0 M.nTasks cs) : combine xorS zeroSums M.T (fun w ↦ (sumsOf L M cs w).getD zeroSums) = (List.range M.nTasks).foldl (taskSums M) zeroSums := by
  have e2 : (fun w ↦ (sumsOf L M cs w).getD zeroSums) = fun w ↦ (passSlot L M).val (cs.filter (·.worker == w)) := by
    funext w
    unfold sumsOf
    by_cases hcs : cs.filter (·.worker == w) = []
    · rw [ite_eq_left hcs, Option.getD_none, hcs]; rfl
    · rw [ite_eq_right hcs, Option.getD_some]
  rw [e2]
  exact slots_total L M ht

section
variable {M : PassModel} {dst : BitVec 64} {cs : List Claim} {d : DataMem} {T : Nat}

omit [Host] in
/-- The blocks of the slots. -/
theorem slotsB_bufL (haft : ∀ w < T, (passSlot (foldLay sl dst) M).After w (cs.filter (·.worker == w)) d) :
    slotsB (passSlot (foldLay sl dst) M) T d = bufL M.group (sumsOf (foldLay sl dst) M cs) (fun w ↦ slotBuf d (foldLay sl dst) w) T 0 := by
  unfold slotsB bufL
  rw [Nat.sub_zero, ← List.range_eq_range']
  refine List.flatMap_congr fun w hw ↦ ?_
  have hw := haft w (List.mem_range.mp hw)
  unfold Layer.WSlot.After at hw
  unfold sumsOf
  show (if wordOf d ((passSlot (foldLay sl dst) M).at_ w) 8 = Layer.emptyWord then [] else [(slotBuf d (foldLay sl dst) w, 38400 * M.group)]) = _
  by_cases hcs : cs.filter (·.worker == w) = []
  · rw [ite_eq_left hcs] at hw
    rw [ite_eq_left hw, ite_eq_left hcs]; rfl
  · rw [ite_eq_right hcs] at hw
    rw [ite_eq_right hw.1, ite_eq_right hcs]; rfl

omit [Host] in
/-- A slot after its worker's claims. -/
theorem slotIs_of {w : Nat} (hm : ∀ u n, u + n ≤ 640 → Mapped d (sl + BitVec.ofNat 64 (640 * w + u)) n) (haft : (passSlot (foldLay sl dst) M).After w (cs.filter (·.worker == w)) d) :
    SlotIs M.group sl (sumsOf (foldLay sl dst) M cs) (fun w ↦ slotBuf d (foldLay sl dst) w) w d := by
  unfold Layer.WSlot.After at haft
  unfold SlotIs sumsOf
  by_cases hcs : cs.filter (·.worker == w) = []
  · rw [ite_eq_left hcs] at haft
    rw [ite_eq_left hcs]
    exact ⟨fun _ ↦ ⟨hm 0 8 (by decide), haft⟩, fun _ h ↦ by cases h⟩
  · rw [ite_eq_right hcs] at haft
    rw [ite_eq_right hcs]
    refine ⟨fun h ↦ (by cases h), fun s' h ↦ ?_⟩
    obtain rfl := Option.some.inj h
    have h2 : SlotHolds (foldLay sl dst) M w _ d := haft.2
    obtain ⟨-, q1, q2, q3⟩ := h2
    refine ⟨?_, ⟨hm 8 8 (by decide), ?_⟩, ?_, fun n hn ↦ ?_⟩
    · have : WordAt d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 0) 8 (4800 * M.group) := q1
      rwa [Prove.add_add_ofNat] at this
    · show _ = (BitVec.ofNat 64 (wordOf d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 8) 8)).toNat
      rw [Prove.add_add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (⟨hm 8 8 (by decide), rfl⟩ : WordAt d _ 8 _))]
    · have : WordAt d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 16) 8 (4800 * M.group) := q2
      rwa [Prove.add_add_ofNat] at this
    · have : WordAt d (sl + BitVec.ofNat 64 (640 * w) + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * n)) 8 _ := q3 n hn
      rwa [Prove.add_add_ofNat, Prove.add_add_ofNat, ← Nat.add_assoc] at this

end

omit [Host] in
/-- **Each row of the table is a task's.** -/
theorem row_task {L : ProverAsm.Model.KeccakGkr.Layer.Rows} {g z : Nat} (hg : 0 < g) (hz : z < L.len) : ∃ t j, t < L.segments * ((L.live + g - 1) / g) ∧ j < min (L.live - g * (t % ((L.live + g - 1) / g))) g ∧
    L.live * (t / ((L.live + g - 1) / g)) + g * (t % ((L.live + g - 1) / g)) + j = z ∧ t / ((L.live + g - 1) / g) = z / L.live ∧ g * (t % ((L.live + g - 1) / g)) + j = z % L.live := by
  have hz : z < L.segments * L.live := hz
  have hl : 0 < L.live := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hz; omega
  have h1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm] at hz; exact hz : z < L.live * L.segments)
  have h2 := Nat.mod_lt z hl
  set n := (L.live + g - 1) / g with hn
  have h3 : z % L.live / g < n := by
    rw [Nat.div_lt_iff_lt_mul hg]
    have h := Nat.div_add_mod (L.live + g - 1) g
    have := Nat.mod_lt (L.live + g - 1) hg
    rw [← hn] at h
    rw [Nat.mul_comm]
    omega
  have h4 : (n * (z / L.live) + z % L.live / g) / n = z / L.live := by rw [Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) h3), Nat.div_eq_of_lt h3, Nat.add_zero]
  have h5 : (n * (z / L.live) + z % L.live / g) % n = z % L.live / g := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  have h6 := Nat.div_add_mod (z % L.live) g
  have h7 := Nat.mod_lt (z % L.live) hg
  have h8 := Nat.div_add_mod z L.live
  refine ⟨n * (z / L.live) + z % L.live / g, z % L.live % g, ?_, ?_, ?_, h4, ?_⟩
  · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h1)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm L.segments]
    omega
  · rw [h5]; omega
  · rw [h4, h5]; omega
  · rw [h5]; omega

theorem FoldE.toL {m : MachineData} (H : FoldE rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb m) : FoldL a i m0 P h x ch tw padsW pw eb m :=
  ⟨H.keep.held, H.keep.next, H.keep.round, H.keep.point.2, H.vec, H.task, H.dst, H.eq, H.eqs, H.tasks.2, H.groups.2⟩

omit [Host] in
theorem fold_call : (1040, some "calloc@GOTPCREL") ∈ callsIn ProverSumsClosure12.code 0 ProverSumsClosure12.code.length := by heavy_decide

/-- **A stop of the fold's job is an end of `prove_layer`.** -/
theorem fold_stop {k1 k2 k3 : Nat} (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2) (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3)
    (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF) {s0 s : MachineState} (h : ClaimNull (foldCalls kF) s) : LayerRefused k s0 s := by
  obtain ⟨x, hx, r, r1, r2, r3, r4⟩ := h
  obtain rfl := List.mem_singleton.mp hx
  have hm := mem_libs (k := kF) fold_call (f := "calloc") (fails := (· = 0)) rfl
  obtain ⟨calls, hc, hm⟩ := jobs_mem (ks := [k1, k2, k3, kF]) (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hm
  exact .inr ⟨calls, hc, _, hm, r, r1, r2, r3, .inl r4⟩

/-- **The fold's dispatch.** -/
theorem SlotCut.dispatch {k1 k2 k3 kA : Nat} (hp : NativeRustcX64.Placed ProverProveLayer.code k) (h1 : NativeRustcX64.Placed ProverPartClosure1.code k1) (h2 : NativeRustcX64.Placed SkipClmulSkipBlockClosure1.code k2)
    (h3 : NativeRustcX64.Placed ProverSumsClosure1.code k3) (h4 : NativeRustcX64.Placed ProverSumsClosure12.code kF) (hpA : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.RoundAdd.code kA) (he : LEntry (a.call rt S m0))
    (F : PassFile (a.call rt S m0)) (L : SiteLib (a.call rt S m0) Sj) (hroom : foldFrame + addFrame + S' ≤ Sj) (hbud : rt.budget ≤ S') (hal : a.table.1.toNat % 8 = 0) (hc : RdCore a i x base tw ts padsW pads)
    (hi : i < a.claim.point.length) (H : SlotCut rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw eb sl st.data) (hpc : st.pc = Host.addrOf (k + 7094)) {s0 : MachineState} :
    Eventually (step1 Host.exe) (fun s ↦ LayerRefused k s0 s ∨ s.pc = Host.addrOf (k + 7231) ∧ ∃ lines' σ' v bf, FoldedCut rt S a i m0 lines' P h x ch tw padsW sp pf pv σ' pw eb sl v bf s.data) st := by
  have hK := foldFit F
  have j := H.siteJob h4 hpA he F hc hi hal hroom hbud
  have hk := H.head he F hpc j.lt
  have hI := (H.foldIn he F hc hi hal hroom hbud (e := st.data.dmem) fun _ _ ↦ rfl).mem
  refine (job_run foldKit hp he hK L H.pt.run hk j).mono fun s hs ↦ hs.imp (fold_stop h1 h2 h3 h4) fun ⟨σ', lines', cs, E⟩ ↦ ?_
  have hr := H.pt.run
  have hR := H.fold.keep.held
  have hz := hR.sizes.1
  have hpz : a.pads.2 = 9600 := hR.sizes.2
  have hlay := hc.foldLay hi ch
  obtain ⟨hlive, hrm⟩ := hc.foldRoom hi ch hR
  obtain ⟨t1, t2, t3⟩ := tasks_le hlive hlay.pow
  obtain ⟨g1, g2, g3⟩ := new_room (ch := ch) he hc hi hR
  have sl0 : (sl, 640 * a.X.T) ∈ (sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb := List.mem_cons_self ..
  set M := foldPM a i h x ch tw padsW st.data.dmem with hM
  set g := min (nextL tw.layout (tw.bound ++ [ch])).m 4 with hg
  have hMg : M.group = g := rfl
  have hBf : ∀ q, foldBf a i h x ch tw padsW sl st.data.dmem q → Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q := fun q hq ↦ foldBf_ours hc hi hR hq
  have hH : ∀ w, (passSlot (foldLay sl (half a (!h)).1) M).slots.H w s.data.dmem =
      if wordOf s.data.dmem (sl + BitVec.ofNat 64 (640 * w)) 8 = 18446744073709551615 then [] else [(slotBuf s.data.dmem (foldLay sl (half a (!h)).1) w, 38400 * g)] := fun w ↦ rfl
  obtain ⟨R, K⟩ := E.run he hK F.free hr H.pt.rsp H.pt.df hBf fun w _ ↦ by
    rw [hH]
    split
    · exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
    · exact ⟨fun b hb ↦ by rw [List.mem_singleton.mp hb]; show 0 < 38400 * g; omega, List.pairwise_singleton _ _⟩
  -- What the dispatch kept.
  have kp : ∀ {q}, Ours (a.call rt S m0) ((sl, 640 * a.X.T) :: foldBl a i P ch tw pw eb) q → ¬foldBf a i h x ch tw padsW sl st.data.dmem q → s.data.dmem.get? q = st.data.dmem.get? q := fun {q} ho hb ↦ by
    have hoff := ours_off he hr ho
    have hkeep : Keep (a.call rt S m0) σ st.data.dmem q := ho.elim (fun ho ↦ rs_keep he hr (out_rs ho)) fun ⟨b, hb, hq⟩ ↦ hr.blk_keep he hb hq
    exact (K.keep q ⟨hkeep, fun hl ↦ hoff.1 (Disp.shared_iff.mpr (.inr hl)), fun hw ↦ hw.elim (fun hw ↦ hoff.1 (.inl hw)) hb⟩).1
  have dsz : dstBytes M ≤ 8 * (half a (!h)).2 := by
    show 38400 * ((nextL tw.layout (tw.bound ++ [ch])).live * (nextL tw.layout (tw.bound ++ [ch])).segments) ≤ _
    have := Nat.mul_le_mul_right (nextL tw.layout (tw.bound ++ [ch])).segments hlive
    omega
  have hdst : ∀ {q}, InRange (half a (!h)).1 (dstBytes M) q → InRange (half a (!h)).1 (8 * (half a (!h)).2) q := fun h ↦ Nat.lt_of_lt_of_le h dsz
  have kb : ∀ {b : Region}, b ∈ foldBl a i P ch tw pw eb → Same (InRange b.1 b.2) st.data.dmem s.data.dmem := fun {b} hb q hq ↦ kp (.inr ⟨b, List.mem_cons_of_mem _ hb, hq⟩) fun hf ↦ hf.elim (fun hf ↦ hr.head_off he hb hq hf)
    fun hf ↦ (hr.block_off he (List.mem_cons_of_mem _ hb) hq).2.2 ⟨_, scratch_rs (List.mem_cons_self ..), half_in hz (!h) (hdst hf)⟩
  have kh : Same (InRange (half a h).1 (38400 * tw.layout.len)) st.data.dmem s.data.dmem := fun q hq ↦ by
    have hq2 : InRange (half a h).1 (8 * (half a h).2) q := Nat.lt_of_lt_of_le hq (by
      have := hR.table.room
      have hl := Nat.mul_le_mul_left tw.layout.segments hR.table.live
      show 38400 * (tw.layout.segments * tw.layout.live) ≤ _
      rw [Nat.mul_comm tw.layout.segments tw.layout.m] at hl
      omega)
    have hq1 := half_in hz h hq2
    refine kp (.inl (.inr ⟨_, List.mem_cons_self .., hq1⟩)) fun hf ↦ hf.elim (fun hf ↦ (hr.block_off he sl0 hf).2.2 ⟨_, scratch_rs (List.mem_cons_self ..), hq1⟩) fun hf ↦ half_apart hz (by omega) h hq2 (hdst hf)
  have kd : Same (InRange a.pads.1 76800) st.data.dmem s.data.dmem := fun q hq ↦ by
    have hq1 : InRange a.pads.1 (8 * a.pads.2) q := by rw [hpz]; exact hq
    have nrs : ∀ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], NoWrap b.1 b.2 := fun b hb ↦ (he.rsOk b (scratch_rs hb)).1
    refine kp (.inl (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq1⟩)) fun hf ↦ hf.elim (fun hf ↦ (hr.block_off he sl0 hf).2.2 ⟨_, scratch_rs (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hq1⟩) fun hf ↦ ?_
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp he.rsApart).2).2).2 |>.1 _ (List.mem_cons_self ..)) (nrs _ (List.mem_cons_self ..))
      (nrs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hq1 (half_in hz (!h) (hdst hf))
  have kf : Same (FrB m0 flR) st.data.dmem s.data.dmem := (K.eff (K := []) fun _ h ↦ absurd h List.not_mem_nil : Eff (a.call rt S m0) [] _ _ _).fr (by decide)
  -- The slots.
  have hslm : ∀ {u n : Nat}, u + n ≤ 640 * a.X.T → Mapped s.data.dmem (sl + BitVec.ofNat 64 u) n := fun {u n} hu t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact E.site.kept _ (fun hm ↦ hr.live_off (hr.blocks _ sl0).1 (inRange_of_lt sl (show u + t < 640 * a.X.T by omega)) |> fun h ↦ by
      rcases hm with hm | hm | ⟨w, hw, hm⟩
      · exact h (.inl hm)
      · exact h (.inr hm)
      · exact (hr.blOff _ sl0 _ (inRange_of_lt _ (show u + t < 640 * a.X.T by omega))).1 (Disp.shared_iff.mpr (.inr ⟨w, hw, hm⟩)))
      (Option.isSome_iff_ne_none.mpr fun e ↦ hr.live_off (hr.blocks _ sl0).1 (inRange_of_lt sl (show u + t < 640 * a.X.T by omega)) (.inr (by rw [e]; rfl)))
  have haft := E.slots.after
  have n0 : ∀ t, M.seg t = t / taskN tw ch ∧ M.r0 t = g * (t % taskN tw ch) ∧ M.n t = min ((nextL tw.layout (tw.bound ++ [ch])).live - g * (t % taskN tw ch)) g ∧
      M.at_ t 0 = (nextL tw.layout (tw.bound ++ [ch])).live * (t / taskN tw ch) + g * (t % taskN tw ch) := fun t ↦ ⟨rfl, rfl, rfl, rfl⟩
  have n1 : M.nTasks = (nextL tw.layout (tw.bound ++ [ch])).segments * taskN tw ch := rfl
  have n2 : ∀ t < M.nTasks, t / taskN tw ch < (nextL tw.layout (tw.bound ++ [ch])).segments := fun t ht ↦ Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← n1]; exact ht)
  have hbl := slotsB_bufL haft
  have hwords : ∀ {o v : Nat} {y : BitVec 64}, WordAt s.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 y.toNat → y = BitVec.ofNat 64 v → v < 2 ^ 64 → FW m0 s.data o v := fun {o v y} h1 h2 h3 ↦ by
    subst h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3, ← lf_eq (a.call rt S m0) o] at h1
    exact h1
  have hT64 : a.X.T < 2 ^ 64 := by have := (hr.block_reg he sl0).2.2.1; unfold NoWrap at this; simp only at this; omega
  have hrows : ∀ t < M.nTasks, Layer.Pass.RowsAt (foldLay sl (half a (!h)).1) M t s.data.dmem := fun t ht ↦ by
    obtain ⟨cs', h4, h5⟩ := E.post
    obtain ⟨c, hc, h8, h9⟩ := OpenFolds.tiles_cover h4 (Nat.zero_le t) ht
    exact h5 c hc t h8 h9
  refine ⟨E.pc, lines', σ', sumsOf (foldLay sl (half a (!h)).1) M cs, fun w ↦ slotBuf s.data.dmem (foldLay sl (half a (!h)).1) w, ⟨E.site.rsp, (E.regs (.rbp, .kept .rbp) (by simp [ProveLayer.foldK])).trans H.pt.rbp, E.site.df, saved_keep' he hr H.pt.saved K fun q hq ↦ .inl fun hs ↦ ?_, by rw [hbl] at R; exact R⟩,
    H.fold.toL.congr kf (fun q hq ↦ ?_) (kb (b := (eb, 24 * 2 ^ (taskPt a i tw ch).length)) (List.mem_cons_self ..)), fun w hw ↦ slotIs_of (fun u n hu ↦ hslm (by have : w < a.X.T := hw; omega)) (haft w hw), ?_, fun z hz' ↦ ⟨?_, fun w hw ↦ ?_⟩,
    ⟨hwords (E.words (496, 8, .kept .r9) (by simp [ProveLayer.foldK]) rfl) H.r9 hT64, ?_⟩, (E.regs (.r12, .kept .r12) (by simp [ProveLayer.foldK])).trans H.r12, (E.regs (.r13, .kept .r10) (by simp [ProveLayer.foldK])).trans H.r10⟩
  · rcases hq with hq | hq | hq
    · exact hr.stackX q (.inl hs) (Disp.shared_iff.mpr (.inr hq))
    · exact hr.stackX q (.inl hs) (.inl hq)
    · exact (ours_off he hr (hBf q hq)).2.2.1 hs
  · rcases hq with ⟨b, hb, hq⟩ | hq | hq
    · exact kb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) q hq
    · exact kh q hq
    · exact kd q hq
  · refine Eq.trans (sumsOf_total (foldLay sl (half a (!h)).1) M (cs := cs) E.slots.tiles) ?_
    have hMp : M = passM (basisAt x.s) x.s (roundData a x.s) a.X.T (nextL tw.layout (tw.bound ++ [ch])) padsW (a.claim.point.drop (i + 2)) M.wr := by simp only [hM, foldPM, foldSW, foldSP, FoldModel.pass, passM]
    rw [hMp]
    refine tasks_sums (tb := basisAt x.s) fun t ht j hj w hw ↦ ?_
    rw [← hMp] at hj ⊢
    have ht : t < M.nTasks := ht
    rw [(n0 t).2.2.1] at hj
    have h9 := fold_row (ch := ch) (x := x) hc hi hR (r := M.r0 t) (j := j) (w := w) (seg := M.seg t) (by rw [(n0 t).1]; exact n2 t ht) (by rw [(n0 t).2.1]; omega) hw
    exact h9
  · have hz' : 38400 * (z + 1) ≤ 38400 * ((nextL tw.layout (tw.bound ++ [ch])).segments * (nextL tw.layout (tw.bound ++ [ch])).live) := Nat.mul_le_mul_left _ hz'
    have := hI.dstNw
    have h7 : 38400 * ((nextL tw.layout (tw.bound ++ [ch])).live * (nextL tw.layout (tw.bound ++ [ch])).segments) = dstBytes M := rfl
    have this : (half a (!h)).1.toNat + dstBytes M ≤ 2 ^ 64 := this
    rw [Nat.mul_comm (nextL tw.layout (tw.bound ++ [ch])).segments, h7] at hz'
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · have hrt := row_task (L := nextL tw.layout (tw.bound ++ [ch])) (g := g) t2 hz'
    rw [show ((nextL tw.layout (tw.bound ++ [ch])).live + g - 1) / g = taskN tw ch from rfl] at hrt
    obtain ⟨t, j, ht, hj, e1, e2, e3⟩ := hrt
    have h7 := hrows t (n1 ▸ ht) j (by rw [(n0 t).2.2.1]; exact hj) w hw
    have h8 := fold_row (ch := ch) (x := x) hc hi hR (r := M.r0 t) (j := j) (w := w) (seg := M.seg t) (by rw [(n0 t).1]; exact n2 t (n1 ▸ ht)) (by rw [(n0 t).2.1]; omega) hw
    have h7 : WordAt s.data.dmem ((half a (!h)).1 + BitVec.ofNat 64 (38400 * (M.at_ t 0 + j) + 8 * w)) 8 (M.wr (M.seg t) (M.r0 t) j w) := h7
    rw [(n0 t).2.2.2, e1, h8, (n0 t).1, (n0 t).2.1, e2, e3] at h7
    rw [Prove.add_add_ofNat]
    unfold newRows
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hz', Option.getD_some]
    exact h7
  · have h3 := E.words (528, 8, .kept .r8) (by simp [ProveLayer.foldK]) rfl
    have h3 : WordAt s.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (512 + 16)) 8 (reg st.data .r8).toNat := h3
    rw [H.r8, ← lf_eq (a.call rt S m0) 512] at h3
    exact h3

end

end

#guard_axioms fold_stop
#guard_axioms SlotCut.dispatch

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
