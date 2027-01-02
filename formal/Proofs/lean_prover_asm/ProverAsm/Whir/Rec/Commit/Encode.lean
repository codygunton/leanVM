module

public import ProverAsm.Whir.Rec.Commit.Sink
public import ProverAsm.Whir.Rec.Commit.Front
public import ProverAsm.Whir.Rec.Commit.Copy
import ProverAsm.Contract.Commit.Equiv
import ProverAsm.Heavy

/-!
# The two calls of a level's encode: what they share (x86-64)

- `RoAt.within`: parts of read-only regions are read-only regions.
- `polyWords_bytes`, `message_ks`: the polynomial's buffer holds the message of the encode, word by word.
- `enc_log`: the block size that the code computes.
- `encRo`: the read-only data that both calls read, `enc_ro` that the entry gives it.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Model.Whir.Recursive (wordAt)
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- The read-only data of the encode's two callees: their tables, the jump table of the gathered pass, two `tls_index`es, the `call` slots of the jobs' vtables and of the sink's. -/
def encRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tableRegions transformTables ++ callerRo ++ [(addrOf sinkL + BitVec.ofNat 64 vtableCall, 8)]

end

public section

/-- **Parts of read-only regions.** -/
theorem _root_.ProverAsm.Whir.Rec.Kit.RoAt.within [Kraken.Labels] {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData}
    {ts ts' : List (BitVec 64 × Nat)} (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (h : ∀ r ∈ ts', 0 < r.2 ∧ ∃ t ∈ ts, ∃ o, r.1 = t.1 + BitVec.ofNat 64 o ∧ o + r.2 ≤ t.2) : RoAt S σ T pool wp tb cell sc blocks ps m0 ts' := by
  have sub : ∀ r ∈ ts', ∃ t ∈ ts, (∀ q, InRange r.1 r.2 q → InRange t.1 t.2 q) ∧ ∃ o, r.1 = t.1 + BitVec.ofNat 64 o ∧ o + r.2 ≤ t.2 := fun r hr ↦ by
    obtain ⟨-, t, ht, o, e, ho⟩ := h r hr
    exact ⟨t, ht, fun q hq ↦ inRange_part (R.off t ht).1.1 ho (by rw [e] at hq; exact hq), o, e, ho⟩
  refine ⟨fun r hr i hi ↦ ?_, fun r hr ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hs, -⟩ := sub r hr
    exact mapped_in (R.map t ht) (hs _ (inRange_lt' hi))
  · obtain ⟨t, ht, hs, o, e, ho⟩ := sub r hr
    obtain ⟨⟨hw, ha⟩, hg⟩ := R.off t ht
    refine ⟨?_, fun l hl i hi hx ↦ hg l hl i hi (hs _ hx)⟩
    have h0 := (h r hr).1
    have hw' : t.1.toNat + t.2 ≤ 2 ^ 64 := hw
    have e1 : r.1.toNat = t.1.toNat + o := by rw [e]; exact toNat_add_ofNat _ _ (by omega)
    refine ⟨show r.1.toNat + r.2 ≤ 2 ^ 64 by omega, ?_⟩
    unfold Apart at ha ⊢
    omega
  · obtain ⟨t, ht, hs, -⟩ := sub r hr
    exact R.free q ⟨t, ht, hs q hq⟩

theorem polyWords_bytes (p : Array E) : (polyWords p).flatMap K.toBytes = p.toList.flatMap E.toBytes := by
  have h : ∀ (l : List E), ((List.range (3 * l.length)).map (wordAt l.toArray)).flatMap K.toBytes = l.flatMap E.toBytes := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x ih =>
      have e : List.range (3 * (l ++ [x]).length) = List.range (3 * l.length) ++ [3 * l.length, 3 * l.length + 1, 3 * l.length + 2] := by
        rw [List.length_append, List.length_singleton, show 3 * (l.length + 1) = 3 * l.length + 1 + 1 + 1 by omega, List.range_succ, List.range_succ, List.range_succ]
        simp
      have e1 : (List.range (3 * l.length)).map (wordAt (l ++ [x]).toArray) = (List.range (3 * l.length)).map (wordAt l.toArray) := List.map_congr_left fun i hi ↦ by
        have hi := List.mem_range.mp hi
        unfold wordAt
        congr 1
        simp [Array.getD, show i / 3 < l.length by omega, show i / 3 < l.length + 1 by omega, List.getElem_append_left]
      have e2 : ∀ j < 3, wordAt (l ++ [x]).toArray (3 * l.length + j) = x.limb ⟨j % 3, Nat.mod_lt _ (by decide)⟩ := fun j hj ↦ by
        unfold wordAt
        have h1 : (3 * l.length + j) / 3 = l.length := by omega
        have h2 : (3 * l.length + j) % 3 = j % 3 := by omega
        simp [h1, h2]
      rw [e, List.map_append, List.flatMap_append, e1, ih, List.flatMap_append]
      congr 1
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have h0 := e2 0 (by decide)
      rw [Nat.add_zero] at h0
      rw [h0, e2 1 (by decide), e2 2 (by decide)]
      rfl
  exact h p.toList

theorem polyWords_len (p : Array E) : (polyWords p).length = 3 * p.size := by simp [polyWords]

/-- **The polynomial's buffer holds the message's words.** -/
theorem message_ks {d : DataMem} {q : BitVec 64} {p : Array E} (h : EsAt d q p.toList) : KsAt d q (polyWords p) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by rw [polyWords_bytes]; exact h2⟩
  rw [polyWords_len]
  rw [Array.length_toList] at h1
  rwa [show 8 * (3 * p.size) = 24 * p.size by omega]

/-- **The lanes of the message** are the columns of the polynomial's words. -/
theorem enc_lane {p : Array E} {L c : Nat} (hp : p.size = 2 ^ (L + 4)) (hc : c < 48) :
    laneMsg (rowsAsLanes (polyWords p) 48 (2 ^ L)) 48 48 (2 ^ L) c = (List.range (2 ^ L)).toArray.map fun x ↦ wordAt p (x * 48 + c) := by
  have h1 : (laneMsg (rowsAsLanes (polyWords p) 48 (2 ^ L)) 48 48 (2 ^ L) c).size = 2 ^ L := by simp [laneMsg]
  refine Array.ext (by rw [h1]; simp) fun i hi _ ↦ ?_
  have hi : i < 2 ^ L := h1 ▸ hi
  have h2 := rowsAsLanes_lane (rows := polyWords p) hc hi
  have h3 : i * 48 + c < 3 * p.size := by
    rw [hp, Nat.pow_add]
    omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (h1.symm ▸ hi), Option.getD_some] at h2
  rw [h2]
  simp [polyWords, h3]

/-- **Before the first deep layer, with no gathered pass, the codeword is the message**, repeated. -/
theorem before_none (N start r l : Nat) (lane : Nat → Array K) (hr : r < 2 ^ N) : beforeDeepAt N start start lane r l = (lane l).getD (r % 2 ^ (N - start)) 0 := by
  unfold beforeDeepAt
  rw [ProverAsm.Contract.Commit.Equiv.stagesBetween_self]
  simp [replicated, hr]

/-- **The block size of the encode**, as the code computes it: every layer is deep. -/
theorem enc_log {T L rate : Nat} (hL : 1 ≤ L) (hr : 1 ≤ rate) (hp : planDeepStart T (L + rate) 48 rate = rate) : chosenLog T (L + rate) 48 rate = max L (min 11 (L + rate - planParLog T (L + rate))) := by
  have h11 : planFit (2 ^ 17) 48 = 11 := by decide +kernel
  unfold chosenLog
  simp only [hp, h11]
  rw [ite_eq_left ⟨by omega, by omega⟩, show L + rate - rate = L by omega]

theorem transform_sub : ∀ t ∈ transformTables, t ∈ recTables ++ calleeTables := by heavy_decide

theorem transform_pos : ∀ t ∈ transformTables, 0 < t.2.length := by heavy_decide

theorem encRo_pos [Kraken.Labels] : ∀ r ∈ encRo, 0 < r.2 := fun r hr ↦ by
  unfold encRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact transform_pos t ht
    · exact callerRo_cases (P := fun r ↦ 0 < r.2) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (fun _ _ ↦ Nat.succ_pos _) r hr
  · obtain rfl := List.mem_singleton.mp hr
    exact Nat.succ_pos _

/-- The vtables that the jobs of the call read. -/
private theorem vt_mem [Kraken.Labels] {v : Label × Label} (hv : v ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) : ((addrOf v.1, vtableCall + 8) : BitVec 64 × Nat) ∈ readOnly :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)))

private theorem jump_mem : (passTable, passArms) ∈ openJumps := List.mem_cons_of_mem _ List.mem_cons_self

private theorem sink_mem : (recSinkVtableLabel, "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_") ∈ whirVtables := by simp [whirVtables]

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The read-only data of the encode.** -/
theorem enc_ro (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) : RoAt S σ T pool wp tb cell sc taken a.ps m0 encRo := by
  refine (ro_of hE hI).within fun r hr ↦ ⟨encRo_pos r hr, ?_⟩
  have whole : r ∈ readOnly → ∃ t ∈ readOnly, ∃ o, r.1 = t.1 + BitVec.ofNat 64 o ∧ o + r.2 ≤ t.2 := fun h ↦ ⟨r, h, 0, (BitVec.add_zero _).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  unfold encRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact whole (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, transform_sub t ht, rfl⟩)))
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact whole (List.mem_append_left _ (List.mem_append_right _ (by simp [recRo, tlsIndexRegions])))
        · exact whole (List.mem_append_left _ (List.mem_append_right _ (by simp [recRo, tlsIndexRegions])))
        · exact whole (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, jump_mem, rfl⟩))))))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        exact ⟨_, vt_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))), vtableCall, rfl, Nat.le_refl _⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨_, vt_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ sink_mem))), vtableCall, rfl, Nat.le_refl _⟩

/-- **That data at a cut**: the tables, the vtables of the jobs and of the sink, the `tls_index`es, the jump table of the gathered pass. -/
theorem enc_data (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (H : Home rt S σ T pool wp tb cell sc taken a.ps m0)
    (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines' own m) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) :
    TablesAt m Sr transformTables ∧ VtablesAt m.dmem transformVtables ∧ VtableSlotAt m.dmem (addrOf sinkL) vtableCall (recSink m0).entry ∧ TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧
      TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧ PassTableAt m.dmem := by
  have R := enc_ro hE hI
  have R0 := ro_of hE hI
  have hcp : CalleesPre S σ T pool wp tb cell recTables _ m0 := hE.pre.2.2.2.2.1
  obtain ⟨-, -, htab, -, -, -, hvt, htm, htw, -, -⟩ := hcp
  obtain ⟨-, -, -, -, hj, hs, -⟩ := hE.jobs
  have map : ∀ {r : BitVec 64 × Nat}, r ∈ encRo → Mapped m.dmem r.1 r.2 := fun hr i hi ↦ (R.now H hk ⟨_, hr, inRange_lt' hi⟩).2.1
  have hx : ∀ {r : BitVec 64 × Nat}, r ∈ callerRo → r ∈ encRo := fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  refine ⟨(R.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)).tablesAt H hk hf hSr fun t ht ↦ htab t (transform_sub t ht), fun v hv ↦ ?_, ?_, ⟨map (hx inTaskIndex_ro), (R.off _ (hx inTaskIndex_ro)).1.1, ?_⟩,
    ⟨map (hx scratchIndex_ro), (R.off _ (hx scratchIndex_ro)).1.1, ?_⟩, (R.off _ (hx passTable_ro)).1.1, fun i hi ↦ ?_⟩
  · have hv' : v ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hv))
    exact ⟨R0.word H hk (vt_mem hv') (Nat.le_refl _) (hvt v hv').1, (hvt v hv').2⟩
  · have hv' : (recSinkVtableLabel, "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_") ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ sink_mem))
    exact ⟨R0.word H hk (vt_mem hv') (Nat.le_refl _) (hvt _ hv').1, (hvt _ hv').2⟩
  · exact R.word H hk (r := (addrOf inTaskTlsIndexLabel, 16)) (o := 8) (hx inTaskIndex_ro) (Nat.le_refl 16) htw
  · exact R.word H hk (r := (addrOf scratchTlsIndexLabel, 16)) (o := 8) (hx scratchIndex_ro) (Nat.le_refl 16) hs.2.2
  · obtain ⟨v, h1, h2⟩ := hj _ jump_mem i hi
    have hi4 : i < 4 := hi
    refine ⟨v.toNat, R.word H hk (r := (addrOf passTable, 16)) (o := 4 * i) (hx passTable_ro) (by show 4 * i + 4 ≤ 16; omega) h1, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    refine h2.trans ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl

end

/-! ## The arguments' regions -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}

/-- **A region that the body hands over**: a range of its frame, or a held block's first bytes. -/
@[expose] def Place (m0 : MachineData) (own : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := (∃ o, r.1 = fr m0 o ∧ o + r.2 + 48 ≤ recFrame) ∨ ∃ b ∈ own, r.1 = b.1 ∧ r.2 ≤ b.2

theorem frame_stk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S) {o n : Nat} (ho : o + n ≤ recFrame) {q : BitVec 64} (hq : InRange (fr m0 o) n q) : scratchRet m0 S q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  have h1 := H.rsp
  have e : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  refine H.stkR.mpr ?_
  rw [toNat_add_ofNat _ _ (by omega), e]
  omega

theorem place_map (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) {r : BitVec 64 × Nat} (h : Place m0 own r) :
    Mapped m.dmem r.1 r.2 := by
  obtain ⟨r1, r2⟩ := r
  rcases h with ⟨o, e, ho⟩ | ⟨b, hb, e, hn⟩
  · obtain rfl := e
    exact (frame_lent H hk hSr ho).2.1
  · obtain rfl := e
    exact fun i hi ↦ (hk.la.2.2 _ (hk.own.live _ hb)).1 i (Nat.lt_of_lt_of_le hi hn)

theorem place_lent (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) {rs : List (BitVec 64 × Nat)}
    (h : ∀ r ∈ rs, Place m0 own r) : Lent S Sr ps own m0 m rs := fun r hr ↦ by
  obtain ⟨r1, r2⟩ := r
  rcases h _ hr with ⟨o, e, ho⟩ | ⟨b, hb, e, hn⟩
  · obtain rfl := e
    have := frame_lent H hk hSr ho
    exact ⟨this.1, this.2.2⟩
  · obtain rfl := e
    have hl := hk.la.2.2 _ (hk.own.live _ hb)
    refine ⟨Nat.le_trans (Nat.add_le_add_left hn _) hl.2.1, fun q hq ↦ ?_⟩
    have hq' : InRange b.1 b.2 q := Nat.lt_of_lt_of_le hq hn
    exact ⟨.inr (.inr ⟨_, hb, hq'⟩), fun hx ↦ hk.own_stk H hb hq' (stk_ret H (hk.callee_ret H (by omega) hSr hx))⟩

/-- Two ranges of the frame. -/
theorem apart_frame (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) {o o' n n' : Nat} (h1 : o + n ≤ recFrame)
    (h2 : o' + n' ≤ recFrame) (h : o + n ≤ o' ∨ o' + n' ≤ o) : Apart (fr m0 o) n (fr m0 o') n' := by
  have n1 := frame_nat H hk hS (o := o) (by omega)
  have n2 := frame_nat H hk hS (o := o') (by omega)
  unfold Apart
  omega

/-- A range of the frame and a held block. -/
theorem apart_held (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) {o n : Nat} (h1 : o + n + 48 ≤ recFrame) (hn : 0 < n)
    {b : BitVec 64 × Nat} (hb : b ∈ own) {k : Nat} (hk0 : 0 < k) (hkb : k ≤ b.2) : Apart (fr m0 o) n b.1 k := by
  have hl := hk.la.2.2 _ (hk.own.live _ hb)
  have n1 := frame_nat H hk hS (o := o) (by omega)
  have := (rspOf m0).isLt
  have hF : recFrame < 2 ^ 64 := by decide
  exact Fragment.apart_of_disjoint hn hk0 (show (fr m0 o).toNat + n ≤ 2 ^ 64 by omega) (Nat.le_trans (Nat.add_le_add_left hkb _) hl.2.1) fun q h2 h3 ↦ hk.own_stk H hb (Nat.lt_of_lt_of_le h3 hkb) (frame_stk H hS (by omega) h2)

/-- Two held blocks. -/
theorem apart_blocks {f : Nat} (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') {k k' : Nat} (h0 : 0 < k) (h1 : k ≤ b.2) (h0' : 0 < k')
    (h1' : k' ≤ b'.2) : Apart b.1 k b'.1 k' := by
  have hl := hk.la.2.2 _ (hk.own.live _ hb)
  have hl' := hk.la.2.2 _ (hk.own.live _ hb')
  exact Fragment.apart_of_disjoint h0 h0' (Nat.le_trans (Nat.add_le_add_left h1 _) hl.2.1) (Nat.le_trans (Nat.add_le_add_left h1' _) hl'.2.1) fun q h2 h3 ↦
    hne (live_eq hk.la (hk.own.live _ hb) (hk.own.live _ hb') (Nat.lt_of_lt_of_le h2 h1) (Nat.lt_of_lt_of_le h3 h1'))

end

/-! ## The state after the call -/

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {d1 : DataMem} {own1 own : List (BitVec 64 × Nat)} {lines' lines'' : Nat → BitVec 64 × Nat} {L L' : List (Nat × Nat)} {b : BitVec 64 × Nat}

/-- **A call that dispatches, frees nothing and leaves one new block `b`.** `hW`: what it wrote beside is in a range `L'` of the frame or in a held block that the cut did not have. -/
theorem Mid.disp (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L m)
    (hSr : Sr + (recFrame + 8) ≤ S) (hD : DispatchRt rt σ' σ'' pool wp cell T { sc with lines := lines' } [] lines'' m m') (hsv : SavedOff (RtMem σ' T lines' m.dmem) m m') (hdf : m'.df = false)
    (hsp : rspOf m' = rspOf m + 8#64) {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ W q)
    (hW : ∀ q, W q → (∃ o n, InRange (fr m0 o) n q ∧ o + n + 48 ≤ recFrame ∧ (o, o + n) ∈ L') ∨ ∃ c ∈ own, c ∉ own1 ∧ InRange c.1 c.2 q)
    (h1 : b ∈ σ''.live) (h2 : b ∉ σ'.live) (h3 : b ∉ ({ sc with lines := lines'' } : Scratches).blocks T) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines'' (b :: own) (L ++ L') m' := by
  have hk := h.kept
  have hS : recFrame + 8 ≤ S := by omega
  have hr := H.rsp
  have hmine : ∀ q, W q → Mine S ps own m0 q := fun q hq ↦ by
    rcases hW q hq with ⟨o, n, hin, ho, -⟩ | ⟨c, hc, -, hin⟩
    · exact ((frame_lent H hk hSr ho).2.2 q hin).1
    · exact .inr (.inr ⟨c, hc, hin⟩)
  have hps : ∀ q, InRange ps proverStateBytes q → ¬ W q := fun q hq hx ↦ by
    rcases hW q hx with ⟨o, n, hin, ho, -⟩ | ⟨c, hc, -, hin⟩
    · exact ps_stk H hq (frame_stk H hS (by omega) hin)
    · exact hk.own_ps H hc hin hq
  have hown : ∀ c ∈ own1, ∀ q, InRange c.1 c.2 q → ¬ W q := fun c hc q hq hx ↦ by
    rcases hW q hx with ⟨o, n, hin, ho, -⟩ | ⟨c', hc', hn, hin⟩
    · exact hk.own_stk H (h.sub c hc) hq (frame_stk H hS (by omega) hin)
    · obtain rfl := live_eq hk.la (hk.own.live _ (h.sub c hc)) (hk.own.live _ hc') hq hin
      exact hn hc
  have hfr : ∀ o < frN, W (slot m0 recFrame o) → ∃ r ∈ L', r.1 ≤ o ∧ o < r.2 := fun o ho hx ↦ by
    rcases hW _ hx with ⟨o', n, hin, ho', hL⟩ | ⟨c, hc, -, hin⟩
    · obtain ⟨i, hi, he⟩ := slot_of hin
      have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho
      have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) (o := o' + i) (by omega)
      rw [he, e2] at e1
      exact ⟨_, hL, by simp only; omega, by simp only; omega⟩
    · have hs := slot_cases H hAr (F := recFrame) (by omega) ho
      exact ((hk.own_src hc hin).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩).elim
  have hnew : b ∉ own := fun hb ↦ h2 (hk.own.live b hb)
  refine ⟨⟨?_, h.frame.trans (frSame_disp H hAr hk hSr hs hfr), h.same.trans (ownSame_disp H hk hSr hs h.sub hown), fun c hc ↦ List.mem_cons_of_mem _ (h.sub c hc)⟩, fun q hq ↦
    (ps_same_disp H hk hSr hs hps _ (List.mem_singleton_self _) q hq).trans (h.state q hq)⟩
  refine hk.dispatch H (by decide) hSr hD (fun q hq hm ↦ hsv.2 q (fun h ↦ hq (.inl h)) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hs hmine (rsp_back H hk hS hsp) hdf (fun c hc ↦ ?_)
    (List.nodup_cons.mpr ⟨hnew, own_nodup hk.own hk.la⟩)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact .inr ⟨h1, hD.2.2.2.2.2.1 _ h1 h2, h3⟩
  · exact .inl ⟨hc, List.not_mem_nil⟩

end

end

#guard_axioms enc_data
#guard_axioms Mid.disp

end ProverAsm.Whir.Rec.Commit
