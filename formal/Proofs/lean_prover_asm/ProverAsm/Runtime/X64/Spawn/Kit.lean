module

public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Value
public import ProverAsm.Runtime.X64.Spawn.Contract

/-!
# A function with a frame, between its calls

`Topology/Body.lean` has the state of a function that meets an `Eff`. This module adds what each such proof repeats: the
frame, the regions of a walk and what a walk and a call keep of them.

- `Fn`: the entry of a function whose frame is the `F` bytes below the entry's RSP. It writes the ranges `ws` of its
  caller's, and reads the ranges `rs`.
- `env`: a walk's environment, its regions the frame (`0`), the ranges `ws`, the windows `wins` on the function's heap
  blocks, then `rs`, read only. `env_wf`: it is well formed.
- `cutS`, `cut_match`: a walk's state.
- `Fn.step`: a walk from a state of the body, to its leaves, each a state of the body.
- `Fn.keep`, `Fn.call_keep`: the words that a walk and a call leave.
- `Fn.callOk`, `Fn.back`: a callee's entry and its return.
- `Eff.of_noEffect`, `Eff.of_memcpy`: calls that do not know the runtime.
-/

namespace ProverAsm.Runtime.Spawn

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome isNone_of_kept)

@[expose] public section

/-- The frame of `F` bytes: its lowest address. -/
abbrev frm (F : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F

/-- The function's writes: its stack and the ranges `ws`. -/
def Wr (S : Nat) (ws : List Blk) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InBlks ws p

/-- **The entry of a function** that takes the blocks `take`, with a frame of `F` bytes, the ranges `ws` of its caller's
to write and `rs` to read. -/
structure Fn [Kraken.Labels] (rt : Runtime) (S F : Nat) (σ0 : RtState) (take : List Blk) (Ws Rs : List Blk)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 take m0
  hF : F ≤ S
  ws : ∀ w ∈ Ws, OutOk σ0 S m0 w.1 w.2 ∧ 0 < w.2 ∧ OffBlks take w.1 w.2
  wsA : Ws.Pairwise fun w w' ↦ Apart w.1 w.2 w'.1 w'.2
  rs : ∀ r ∈ Rs, CallerBytes σ0 S m0 r.1 r.2 ∧ 0 < r.2 ∧ OffBlks take r.1 r.2
  wr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2

/-- **The windows on the function's blocks**, `L`: each a range of their bytes, pairwise apart. -/
def Wins (L wins : List Blk) : Prop :=
  (∀ w ∈ wins, NoWrap w.1 w.2 ∧ 0 < w.2 ∧ ∀ i < w.2, InBlks L (w.1 + BitVec.ofNat 64 i)) ∧
    wins.Pairwise fun w w' ↦ Apart w.1 w.2 w'.1 w'.2

/-- **A walk's environment** from `m`. -/
def env (F : Nat) (ws wins rs : List Blk) (m0 : MachineData) (vars : Nat → BitVec 64) (ret : BitVec 64)
    (m : MachineData) : Env :=
  { Env.ofMachine m (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs) vars ret with
    roRegions := List.range' ((ws ++ wins).length + 1) rs.length }

/-- A walk's state. -/
def cutS (sizes : List Nat) (regs : List (Reg64 × Sym)) (labs : List (Label × Nat)) (bounds : List (Sym × Nat))
    (aliases : List (Sym × Nat × Int)) (known : List Write) (ro : List Nat) : SState :=
  { init sizes regs labs bounds aliases with known := known, roRegions := ro }

/-- The ranges `lim` of a walk's writes lie in the regions `l`. -/
def LimIn (l : List Blk) (lim : List (Nat × Nat × Nat)) : Prop :=
  AllOf (fun q ↦ ∃ w, l[q.1]? = some w ∧ Nat.ble q.2.2 w.2 = true) lim

/-- The ranges `lim` leave the frame from `lo` on. -/
def limLow (lo : Nat) (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q ↦ q.1 != 0 || Nat.ble q.2.2 lo

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S F S' : Nat} {σ0 σ σ' : RtState} {take ws rs wins L L' R : List Blk}
  {m0 m m1 m2 : MachineData} {vars : Nat → BitVec 64} {ret a p : BitVec 64} {n o v : Nat} {G : BitVec 64 → Prop}
  {lim : List (Nat × Nat × Nat)}

omit [Kraken.Labels] in
theorem at0 {d : DataMem} (h : WordAt d a n v) : WordAt d (a + BitVec.ofNat 64 0) n v := by
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
theorem offBlks_nil : OffBlks [] a n := fun _ _ ↦ not_inBlks_nil

/-! ## The entry -/

theorem Fn.pre (h : Fn rt S F σ0 take ws rs m0) : RtPre rt S σ0 m0 := h.ok.1.1

theorem Fn.take_off (h : Fn rt S F σ0 take ws rs m0) : ∀ p, InBlks take p → ¬ scratchRet m0 S p := h.ok.2.2

theorem Fn.frm_toNat (h : Fn rt S F σ0 take ws rs m0) : (frm F m0).toNat = (rspOf m0).toNat - F :=
  toNat_sub_of_le (Nat.le_trans h.hF h.pre.1.1)

omit [Kraken.Labels] in
/-- RSP at the entry. -/
theorem frm_top (F : Nat) (m0 : MachineData) : frm F m0 + BitVec.ofNat 64 F = rspOf m0 := BitVec.sub_add_cancel _ _

/-- The address of a byte of the frame. -/
theorem Fn.frm_at (h : Fn rt S F σ0 take ws rs m0) {o : Nat} (ho : o < F + 8) :
    (frm F m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - F + o := by
  have h1 := h.pre.1.1
  have h2 := h.pre.1.2.1
  have h3 := h.hF
  have hf := h.frm_toNat
  rw [toNat_add_of_lt (by omega), hf]

/-- The frame's bytes are the stack's. -/
theorem Fn.frm_scr (h : Fn rt S F σ0 take ws rs m0) {o : Nat} (ho : o < F + 8) :
    scratchRet m0 S (frm F m0 + BitVec.ofNat 64 o) := by
  have h1 := h.pre.1.1
  have h2 := h.pre.1.2.1
  have h3 := h.hF
  rw [scratchRet_iff h1 h2, h.frm_at ho]
  omega

theorem Fn.frm_noWrap (h : Fn rt S F σ0 take ws rs m0) : NoWrap (frm F m0) (F + 8) := by
  have h1 := h.pre.1.1
  have h2 := h.pre.1.2.1
  have h3 := h.hF
  have hf := h.frm_toNat
  unfold NoWrap
  omega

/-- A byte of the stack is not the runtime's, unmapped, or a taken block's. -/
theorem Fn.scr_zone (h : Fn rt S F σ0 take ws rs m0) (hp : scratchRet m0 S p) : ¬ Zone σ0 take m0 p :=
  zone_off_stack h.pre h.take_off hp

/-- A byte of `ws`. -/
theorem Fn.ws_byte (h : Fn rt S F σ0 take ws rs m0) (hp : InBlks ws p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 take m0 p ∧ ¬ scratchRet m0 S p := by
  obtain ⟨w, hw, hp⟩ := hp
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  obtain ⟨⟨hc, -⟩, -, ht⟩ := h.ws w hw
  exact ⟨hc.1 i hi, not_zone hc ht i hi, (hc.2.2 i hi).2⟩

/-- A byte of `rs`. -/
theorem Fn.rs_byte (h : Fn rt S F σ0 take ws rs m0) {r : Blk} (hr : r ∈ rs) {i : Nat} (hi : i < r.2) :
    ¬ Zone σ0 take m0 (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hc, -, ht⟩ := h.rs r hr
  exact ⟨not_zone hc ht i hi, (hc.2.2 i hi).2⟩

omit [Kraken.Labels] in
theorem scratch_ret {m : MachineData} (h : StackOk m S) (hp : scratch m S p) : scratchRet m S p := by
  have h1 := h.1
  have h2 := h.2.1
  rw [scratch_iff h1] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **The function's writes are its own.** -/
theorem Fn.wrOk (h : Fn rt S F σ0 take ws rs m0) : WrOk σ0 take m0 (Wr S ws m0) := by
  refine ⟨fun p hp ↦ ?_, fun l hl i hi hp ↦ ?_⟩
  · rcases hp with hp | hp
    · have hs := scratch_ret h.pre.1 hp
      exact ⟨stackOk_mapped h.pre.1 hs, h.scr_zone hs⟩
    · exact ⟨(h.ws_byte hp).1, (h.ws_byte hp).2.1⟩
  · rcases hp with hp | ⟨w, hw, hp⟩
    · exact h.pre.2.2.2.2.2 l hl i hi (scratch_ret h.pre.1 hp)
    · exact (h.ws w hw).1.2 l hl i hi hp

/-- **A GOT slot of the runtime's** as a range to read: its word, the caller's bytes, off the taken blocks. -/
theorem got_slot (h : CallOk rt S σ0 take m0) {l : Label} (hl : l ∈ runtimeSyms) :
    WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ CallerBytes σ0 S m0 (gotAddr l) 8 ∧
      OffBlks take (gotAddr l) 8 := by
  obtain ⟨⟨h1, -, -⟩, ⟨R, hR⟩, -⟩ := h
  obtain ⟨h2, h3, h4⟩ := h1.2.2.2.2.1.1 l hl
  exact ⟨h2, ⟨h2.1, h3, fun i hi ↦ ⟨h4 i hi, h1.2.2.2.2.2 l hl i hi⟩⟩, fun i hi ⟨b, hb, hp⟩ ↦
    h1.2.2.2.2.1.2.1 b (hR.mem_iff.mpr (List.mem_append_left _ hb)) l hl i hi hp⟩

/-- A range to write is apart from the runtime's GOT slots. -/
theorem apart_got {l : Label} (h : OutOk σ0 S m0 a n) (hn : 0 < n) (hg : CallerBytes σ0 S m0 (gotAddr l) 8)
    (hl : l ∈ runtimeSyms) :
    Apart a n (gotAddr l) 8 :=
  Or.symm (apart_of_off (by decide) hn hg.2.1 h.1.2.1 fun i hi ↦ h.2 l hl i hi)

/-! ## A walk's environment -/

/-- **A walk's environment is well formed.** -/
theorem env_wf (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins) :
    (env F ws wins rs m0 vars ret m).WFRo := by
  have hfn := h.frm_noWrap
  have hfr : ∀ q : Blk, 0 < q.2 → NoWrap q.1 q.2 → (∀ i < q.2, ¬ scratchRet m0 S (q.1 + BitVec.ofNat 64 i)) →
      Apart (frm F m0) (F + 8) q.1 q.2 := fun q h0 hn hq ↦
    Or.symm (apart_of_off h0 (by omega) hn hfn fun i hi hin ↦ by
      obtain ⟨j, hj, he⟩ := inRange_off hin
      exact hq i hi (he ▸ h.frm_scr hj))
  have hwz : ∀ w ∈ wins, ∀ i < w.2, Zone σ0 take m0 (w.1 + BitVec.ofNat 64 i) := fun w hw' i hi ↦
    hB.zone _ ((hw.1 w hw').2.2 i hi)
  refine wfRo_split ((frm F m0, F + 8) :: (ws ++ wins)) rs rfl rfl (fun r hr ↦ ?_) ?_ fun w hw' r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨fun i hi ↦ hB.stack h.pre h.take_off _ (h.frm_scr hi), hfn⟩
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨⟨hc, -⟩, -, ht⟩ := h.ws r hr
          exact ⟨fun i hi ↦ hB.kept _ (not_zone hc ht i hi) (hc.1 i hi), hc.2.1⟩
        · exact ⟨fun i hi ↦ (hB.blk_byte ((hw.1 r hr).2.2 i hi)).1, (hw.1 r hr).1⟩
    · obtain ⟨hc, -, ht⟩ := h.rs r hr
      exact ⟨fun i hi ↦ hB.kept _ (not_zone hc ht i hi) (hc.1 i hi), hc.2.1⟩
  · refine List.Pairwise.cons (fun q hq ↦ ?_) (List.pairwise_append.mpr ⟨h.wsA, hw.2, fun w hw' q hq ↦ ?_⟩)
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨⟨hc, -⟩, h0, -⟩ := h.ws q hq
        exact hfr q h0 hc.2.1 fun i hi ↦ (hc.2.2 i hi).2
      · exact hfr q (hw.1 q hq).2.1 (hw.1 q hq).1 fun i hi hs ↦ h.scr_zone hs (hwz q hq i hi)
    · obtain ⟨⟨hc, -⟩, h0, -⟩ := h.ws w hw'
      refine Or.symm (apart_of_off (hw.1 q hq).2.1 h0 (hw.1 q hq).1 hc.2.1 fun i hi hin ↦ ?_)
      exact (h.ws_byte ⟨w, hw', hin⟩).2.1 (hwz q hq i hi)
  · obtain ⟨hc, h0, -⟩ := h.rs r hr
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact hfr r h0 hc.2.1 fun i hi ↦ (hc.2.2 i hi).2
    · rcases List.mem_append.mp hw' with hw' | hw'
      · exact h.wr w hw' r hr
      · refine apart_of_off (hw.1 w hw').2.1 h0 (hw.1 w hw').1 hc.2.1 fun i hi hin ↦ ?_
        obtain ⟨j, hj, he⟩ := inRange_off hin
        exact (h.rs_byte hr hj).1 (he ▸ hwz w hw' i hi)

omit [Kraken.Labels] in
theorem wins_nil : Wins L [] := ⟨fun _ h ↦ (nomatch h), List.Pairwise.nil⟩

omit [Kraken.Labels] in
/-- One window. -/
theorem wins_one (h1 : NoWrap a n) (h2 : 0 < n) (h3 : ∀ i < n, InBlks L (a + BitVec.ofNat 64 i)) : Wins L [(a, n)] :=
  ⟨fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨h1, h2, h3⟩, List.pairwise_singleton _ _⟩

/-- **A walk's state holds** at `m`. -/
theorem cut_match {sizes : List Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)} {known : List Write} {ro : List Nat}
    (hro : ro = List.range' ((ws ++ wins).length + 1) rs.length)
    (hz : RegionsOk sizes (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs))
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env F ws wins rs m0 vars ret m)) regs)
    (hl : AllOf (fun q ↦ (env F ws wins rs m0 vars ret m).base q.2 = (Kraken.Labels.label! q.1).toBitVec) labs)
    (hb : AllOf (fun q ↦ (q.1.eval (env F ws wins rs m0 vars ret m)).toNat < q.2) bounds)
    (ha : AllOf (fun q ↦ q.1.eval (env F ws wins rs m0 vars ret m) =
      (env F ws wins rs m0 vars ret m).base q.2.1 + BitVec.ofInt 64 q.2.2) aliases)
    (hk : AllOf (fun w ↦ ∃ (b : BitVec 64) (x : BitVec 64), (env F ws wins rs m0 vars ret m).base w.r = b ∧
      w.v.eval (env F ws wins rs m0 vars ret m) = x ∧ WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat) known) :
    Match (env F ws wins rs m0 vars ret m) (cutS sizes regs labs bounds aliases known ro) m := by
  subst hro
  exact { match_ofMachine_ro (m := m) (vars := vars) (ret := ret)
    (ro := List.range' ((ws ++ wins).length + 1) rs.length)
      hz hr hl hb ha with
    known := fun w hw i hi ↦ by
      obtain ⟨b, x, h1, h2, h3⟩ := mem_of_allOf hk hw
      show m.dmem.get? ((env F ws wins rs m0 vars ret m).base w.r + _) = some (byteOf (w.v.eval _) i)
      rw [h1, h2]
      exact h3.bytes i hi }

/-! ## What a walk writes -/

/-- **Where a walk's writes are**: in the frame, in `ws` or in the windows. -/
theorem lim_cases (h : Fn rt S F σ0 take ws rs m0) (hw : Wins L wins)
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (hp : InLim (env F ws wins rs m0 vars ret m) lim p) :
    (∃ q ∈ lim, q.1 = 0 ∧ (rspOf m0).toNat - F ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - F + q.2.2 ∧ q.2.2 ≤ F) ∨
      InBlks ws p ∨ InBlks wins p := by
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := hp
  obtain ⟨w, hw1, hw2⟩ := mem_of_allOf hl hq
  have hle := Nat.le_of_ble_eq_true hw2
  clear hw2
  obtain ⟨r, lo, hi⟩ := q
  simp only at hb h3 h4 hw1 hle
  cases r with
  | zero =>
    cases hb
    cases hw1
    have hf := h.frm_toNat
    exact .inl ⟨_, hq, rfl, by omega, by simp only; omega, hle⟩
  | succ r =>
    have hw1 : (ws ++ wins)[r]? = some w := hw1
    have hlt := (List.getElem?_eq_some_iff.mp hw1).1
    have hb : (((frm F m0, F + 8) :: (ws ++ wins)) ++ rs)[r + 1]? = some (b, sz) := hb
    rw [List.getElem?_append_left (by simpa using hlt)] at hb
    have hb : (ws ++ wins)[r]? = some (b, sz) := hb
    obtain rfl := Option.some.inj (hw1.symm.trans hb)
    have hin : NoWrap b sz → InRange b sz p := fun hn ↦ (Sym.inRange_iff hn).mpr ⟨by omega, by simp only at hle; omega⟩
    rcases List.mem_append.mp (List.mem_of_getElem? hw1) with hm | hm
    · exact .inr (.inl ⟨_, hm, hin (h.ws _ hm).1.1.2.1⟩)
    · exact .inr (.inr ⟨_, hm, hin (hw.1 _ hm).1⟩)

omit [Kraken.Labels] in
theorem wins_in (hw : Wins L wins) (hp : InBlks wins p) : InBlks L p := by
  obtain ⟨w, hm, hp⟩ := hp
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  exact (hw.1 w hm).2.2 i hi

/-- They are the function's, or in its blocks. -/
theorem lim_wr (h : Fn rt S F σ0 take ws rs m0) (hw : Wins L wins) (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hp : InLim (env F ws wins rs m0 vars ret m) lim p) : Wr S ws m0 p ∨ InBlks L p := by
  rcases lim_cases h hw hl hp with ⟨q, -, -, h1, h2, h3⟩ | h' | h'
  · have h4 := h.pre.1.1
    have h5 := h.hF
    refine .inl (.inl ?_)
    rw [scratch_iff h4]
    omega
  · exact .inl (.inr h')
  · exact .inr (wins_in hw h')

/-- **A word of the frame through a walk** that writes the frame below it. -/
theorem Fn.keep (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins)
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim)) (ho : limLow o lim = true)
    (hn : o + n ≤ F + 8) (hv : WordAt m.dmem (frm F m0 + BitVec.ofNat 64 o) n v) :
    WordAt m1.dmem (frm F m0 + BitVec.ofNat 64 o) n v := hv.of_agree fun i hi ↦ hs _ fun hp ↦ by
  rw [addr_add] at hp
  have hsr := h.frm_scr (o := o + i) (by omega)
  rcases lim_cases h hw hl hp with ⟨q, hq, h0, -, h2, -⟩ | h' | h'
  · have h3 := List.all_eq_true.mp ho q hq
    rw [h0] at h3
    have h3 : Nat.ble q.2.2 o = true := by simpa using h3
    have h3 := Nat.le_of_ble_eq_true h3
    rw [h.frm_at (by omega)] at h2
    omega
  · exact (h.ws_byte h').2.2 hsr
  · exact h.scr_zone hsr (hB.zone _ (wins_in hw h'))

/-- What one leaf of a walk writes, more exactly than the walk's ranges. -/
theorem leaf_same (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins)
    {Sy : SState} (hm : Match (env F ws wins rs m0 vars ret m) Sy m1) (hl : writesWithin Sy lim = true) :
    SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim) :=
  hm.sameOutside_within (env_wf h hB hw) hl

/-- The writes of a walk that writes `hi` bytes of the frame and nothing else. -/
theorem Fn.lim_frm {hi : Nat} (h : Fn rt S F σ0 take ws rs m0) (hh : hi ≤ F)
    (hp : InLim (env F ws wins rs m0 vars ret m) [(0, 0, hi)] p) :
    (rspOf m0).toNat - F ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - F + hi ∧ scratchRet m0 S p := by
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := hp
  rw [List.mem_singleton] at hq
  subst hq
  cases hb
  have hf := h.frm_toNat
  have h1 := h.pre.1.1
  have h2 := h.hF
  simp only at h3 h4
  refine ⟨by omega, by omega, ?_⟩
  rw [scratchRet_iff h1 h.pre.1.2.1]
  omega

/-- **A byte of the function's blocks through a walk** that writes it in no window. -/
theorem Fn.zone_keep (h : Fn rt S F σ0 take ws rs m0) (hw : Wins L wins)
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim)) (hz : Zone σ0 take m0 p)
    (hn : ¬ InBlks wins p) : m1.dmem.get? p = m.dmem.get? p := hs p fun hp ↦ by
  rcases lim_cases h hw hl hp with ⟨q, -, -, h1, h2, h3⟩ | h' | h'
  · refine h.scr_zone ?_ hz
    have h4 := h.pre.1.1
    have h5 := h.hF
    rw [scratchRet_iff h4 h.pre.1.2.1]
    omega
  · exact (h.ws_byte h').2.1 hz
  · exact hn h'

omit [Kraken.Labels] in
/-- A word of the caller's memory, or of one of the function's ranges, that a walk does not write. -/
theorem keep_off (hs : SameOutside m.dmem m1.dmem (InLim (env F ws wins rs m0 vars ret m) lim))
    (ho : ∀ i < n, ¬ InLim (env F ws wins rs m0 vars ret m) lim (a + BitVec.ofNat 64 i))
    (hv : WordAt m.dmem a n v) : WordAt m1.dmem a n v := hv.of_agree fun i hi ↦ hs _ (ho i hi)

end

section
variable [Host] {rt : Runtime} {S F : Nat} {σ0 σ : RtState} {take ws rs wins L R : List Blk} {m0 : MachineData}
  {vars : Nat → BitVec 64} {ret : BitVec 64} {code : List Directive} {k i : Nat} {jt : List (Nat × Nat)}
  {cuts : List Nat} {C : SState} {lv : List Leaf}

/-- **No region of a walk of the body holds a byte of the runtime's.** -/
theorem Fn.regions_off (h : Fn rt S F σ0 take ws rs m0) {m : MachineData}
    (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) (hw : Wins L wins) :
    ∀ r ∈ (env F ws wins rs m0 vars ret m).regions, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) := by
  intro r hr i hi ho
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact h.scr_zone (h.frm_scr hi) (hB.own _ ho)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (h.ws_byte ⟨r, hr, Hrk.inRange_at (h.ws r hr).1.1.2.1 hi⟩).2.1 (hB.own _ ho)
      · exact (hB.blk_byte ((hw.1 r hr).2.2 i hi)).2 ho
  · exact (h.rs_byte hr hi).1 (hB.own _ ho)

/-- `walk_run` under `tr`, the walk's regions off the runtime's memory. -/
theorem walk_runO {tr : Steps} [Takes rt tr] {d : DataMem} (hi : rt.Inv σ d) {S : SState}
    (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (ho : ∀ r ∈ env.regions, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) (lim : List (Nat × Nat × Nat))
    (hlim : ∀ lf ∈ lv, writesWithin lf.S lim = true) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Kept env.mem0 st'.data.dmem →
      SameOutside env.mem0 st'.data.dmem (InLim env lim) → Eventually tr R st') : Eventually tr R st :=
  walk_casesO hi hp hw hwf hret ho hpc hm fun lf hlf st' h ↦
    cont lf hlf st' h (h.1.kept_ro hwf) (h.1.sameOutside_within hwf (hlim lf hlf))

/-- **A walk from a state of the body**: at each leaf a state of the body, its writes in the ranges `lim`. -/
theorem Fn.step {tr : Steps} [Takes rt tr] (h : Fn rt S F σ0 take ws rs m0) (hp : NativeRustcX64.Placed code k)
    {st : MachineState}
    (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L st.data) (hw : Wins L wins) (hrun : run code jt cuts i C = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (env F ws wins rs m0 vars ret st.data) k) lv)
    (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match (env F ws wins rs m0 vars ret st.data) C st.data) (lim : List (Nat × Nat × Nat))
    (hl : LimIn ((frm F m0, F) :: (ws ++ wins)) lim) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (env F ws wins rs m0 vars ret st.data) k st' →
      Body rt σ0 take (Wr S ws m0) R m0 σ L st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (env F ws wins rs m0 vars ret st.data) lim) →
      Eventually tr Q st') lv) : Eventually tr Q st :=
  walk_runO hB.at_.1 hp hrun (env_wf h hB hw) (fun _ hlf ↦ mem_of_allOf hret hlf) (h.regions_off hB hw) hpc hm lim
    (fun lf hlf ↦ List.all_eq_true.mp hlim lf hlf)
    fun _ hlf st' hh hk hs ↦ mem_of_allOf cont hlf st' hh
      (hB.write h.wrOk hk hs fun _ hp ↦ lim_wr h hw hl hp) hs

/-- A callee that may stop. -/
theorem call_orR {tr : Steps} {Stp : MachineState → Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {st : MachineState} (h : ProverAsm.Runtime.X64.Fmt.SpecOr tr Stp entry P Q)
    (hpc : st.pc = entry) (hp : P st.data) : Eventually tr (fun st' ↦
      (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st.data st'.data) ∨ Stp st') st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = entry := hpc
  subst hpc
  exact h d hp

omit [Host] in
/-- A callee that does not stop. -/
theorem call_R {tr : Steps} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {st : MachineState} (h : SpecR tr entry P Q) (hpc : st.pc = entry) (hp : P st.data) : Eventually tr (fun st' ↦
      st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st.data st'.data) st := by
  obtain ⟨d, pc⟩ := st
  have hpc : pc = entry := hpc
  subst hpc
  exact h d hp

/-- `handle_alloc_error`. -/
theorem stop_alloc {tr : Steps} {Q : MachineState → Prop} {st : MachineState}
    (h : st.pc = Kraken.label! handleAllocErrorLabel) : Eventually tr (fun st ↦ Q st ∨ AllocStop st) st :=
  .done _ (.inr (.inl h))

/-- `raw_vec::handle_error` with a layout's alignment in RDI: a failed allocation, not a capacity overflow. -/
theorem stop_vec {tr : Steps} {Q : MachineState → Prop} {st : MachineState}
    (h : st.pc = Kraken.label! rawVecHandleErrorLabel) (h1 : reg st.data .rdi = 1#64) :
    Eventually tr (fun st ↦ Q st ∨ AllocStop st) st :=
  .done _ (.inr (.inr ⟨h, by rw [h1]; decide⟩))

end

section
variable [Kraken.Labels] {rt : Runtime} {S F S' : Nat} {σ0 σ σ' : RtState} {take ws rs L L' R tk gv : List Blk}
  {m0 m m1 m2 : MachineData} {a p : BitVec 64} {n o v : Nat} {G : BitVec 64 → Prop} {E : Env}

/-! ## A call: RSP at the frame's base -/

/-- **A callee's entry**, with the blocks it takes. -/
theorem Fn.callOk (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hr : rspOf m = frm F m0) (hS : F + S' ≤ S) (h16 : F % 16 = 0) (hd : m.df = false) (hL : L.Perm (tk ++ L')) :
    CallOk rt S' σ tk m := hB.callOk h.ok hr hS h16 hd hL

/-- The callee's stack is the function's, below its frame. -/
theorem Fn.call_scr (h : Fn rt S F σ0 take ws rs m0) (hr : rspOf m = frm F m0) (hS : F + S' ≤ S)
    (hp : scratch m S' p) : scratch m0 S p ∧ p.toNat < (rspOf m0).toNat - F := by
  have h1 := h.pre.1.1
  have hf := h.frm_toNat
  rw [scratch_iff (by rw [hr]; omega), hr, hf] at hp
  rw [scratch_iff h1]
  omega

/-- **The body after a call** that writes `G`. -/
theorem Fn.back (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m1 = frm F m0) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → Wr S ws m0 p ∨ InBlks L p) : Body rt σ0 take (Wr S ws m0) R m0 σ' (gv ++ L') m2 :=
  hB.call e hL fun p hp ↦ hp.elim (hG p) fun hp ↦ .inl (.inl (h.call_scr hr hS hp).1)

/-- **A word through a call** that writes `G`: one that is not in the function's zone, on the callee's stack or in
`G`. -/
theorem Fn.call_keep (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m1 = frm F m0) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hz : ∀ i < n, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ Zone σ0 take m0 (a + BitVec.ofNat 64 i))
    (hs : ∀ i < n, ¬ (a + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - F ∨ ¬ scratchRet m0 S (a + BitVec.ofNat 64 i))
    (hG : ∀ i < n, ¬ G (a + BitVec.ofNat 64 i)) (hv : WordAt m1.dmem a n v) : WordAt m2.dmem a n v :=
  hv.of_agree fun i hi ↦ e.post.2.2.2.1 _ fun hp ↦ by
    obtain ⟨h1, h2⟩ := hz i hi
    rcases hp with hp | hp | (hp | hp) | hp
    · exact h2 (hB.own _ hp)
    · obtain ⟨h3, h4⟩ := h.call_scr hr hS hp
      exact (hs i hi).elim (fun h ↦ h h4) fun h' ↦ h' (scratch_ret h.pre.1 h3)
    · exact hG i hi hp
    · obtain ⟨b, hb, hp⟩ := hp
      exact h2 (hB.zone _ ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩)
    · exact not_isNone_of_isSome (hB.kept _ h2 h1) hp

/-- **A word of the frame through a call** that does not write it. -/
theorem Fn.call_frm (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m1 = frm F m0) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (hn : o + n ≤ F + 8) (hG : ∀ i < n, ¬ G (frm F m0 + BitVec.ofNat 64 (o + i)))
    (hv : WordAt m1.dmem (frm F m0 + BitVec.ofNat 64 o) n v) : WordAt m2.dmem (frm F m0 + BitVec.ofNat 64 o) n v :=
  h.call_keep hB e hr hS hL (fun i hi ↦ by
      rw [addr_add]
      have := h.frm_scr (o := o + i) (by omega)
      exact ⟨stackOk_mapped h.pre.1 this, h.scr_zone this⟩)
    (fun i hi ↦ .inl (by rw [addr_add, h.frm_at (by omega)]; omega))
    (fun i hi ↦ by rw [addr_add]; exact hG i hi) hv

/-- A word of the function's ranges `ws` through a call that does not write it. -/
theorem Fn.call_ws (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m1)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m1 = frm F m0) (hS : F + S' ≤ S) (hL : L.Perm (tk ++ L'))
    (ha : ∀ i < n, InBlks ws (a + BitVec.ofNat 64 i)) (hG : ∀ i < n, ¬ G (a + BitVec.ofNat 64 i))
    (hv : WordAt m1.dmem a n v) : WordAt m2.dmem a n v :=
  h.call_keep hB e hr hS hL (fun i hi ↦ ⟨(h.ws_byte (ha i hi)).1, (h.ws_byte (ha i hi)).2.1⟩)
    (fun i hi ↦ .inr (h.ws_byte (ha i hi)).2.2) hG hv

/-- A word of the caller's that the function only reads, at any state of the body. -/
theorem Fn.rs_word (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m) {r : Blk}
    (hr : r ∈ rs) {o : Nat} (ho : o + n ≤ r.2) (hv : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hB.word hv (fun i hi ↦ by rw [addr_add]; exact (h.rs_byte hr (by omega)).1) fun i hi hw ↦ by
    rw [addr_add] at hw
    rcases hw with hw | ⟨w, hw, hp⟩
    · exact (h.rs_byte hr (by omega)).2 (scratch_ret h.pre.1 hw)
    · have hc := (h.rs r hr).1
      exact not_inRange_of_apart (h.ws w hw).1.1.2.1 hc.2.1 (h.wr w hw r hr) hp (Hrk.inRange_at hc.2.1 (by omega))

/-! ## The return -/

/-- A word of the frame, as a walk loads it. -/
theorem load_frm {x : BitVec 64} (hb : E.base 0 = frm F m0)
    (h : WordAt E.mem0 (frm F m0 + BitVec.ofNat 64 o) 8 x.toNat) : (Sym.load 0 o 8).eval E = x :=
  (load_word (by rw [hb]) h).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

/-- The return address's word at the entry. -/
theorem Fn.ret_word (h : Fn rt S F σ0 take ws rs m0) :
    WordAt m0.dmem (frm F m0 + BitVec.ofNat 64 F) 8 (retOf m0).toBitVec.toNat := by
  rw [frm_top]
  refine wordAt_ret fun i hi ↦ ?_
  have := h.frm_scr (o := F + i) (by omega)
  rw [← addr_add, frm_top] at this
  exact stackOk_mapped h.pre.1 this

omit [Kraken.Labels] in
/-- RSP after the function's `ret`. -/
theorem frm_ret (F : Nat) (m0 : MachineData) : frm F m0 + BitVec.ofNat 64 (F + 8) = rspOf m0 + 8#64 := by
  rw [← addr_add, frm_top]

/-- A pointer into the frame. -/
theorem ptr_frm {vars : Nat → BitVec 64} {ret : BitVec 64} {wins : List Blk} (o : Nat) :
    (Sym.ptr 0 (o : Int)).eval (env F ws wins rs m0 vars ret m) = frm F m0 + BitVec.ofNat 64 o := by
  show frm F m0 + BitVec.ofInt 64 (o : Int) = _
  rw [BitVec.ofInt_natCast]

/-- **The `n` bytes at `o` of the frame, above the callee's return address, as a callee's out bytes.** -/
theorem Fn.frm_out (h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hr : rspOf m = frm F m0) (hS : F + S' ≤ S) (h8 : 8 ≤ o) (hn : o + n ≤ F + 8) :
    OutOk σ S' m (frm F m0 + BitVec.ofNat 64 o) n ∧ OffBlks L (frm F m0 + BitVec.ofNat 64 o) n := by
  have h1 := h.pre.1.1
  have hsc : ∀ i < n, scratchRet m0 S (frm F m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact h.frm_scr (by omega)
  refine ⟨⟨?_, fun l hl i hi hin ↦ ?_⟩, fun i hi hb ↦ h.scr_zone (hsc i hi) (hB.zone _ hb)⟩
  · by_cases h0 : n = 0
    · subst h0
      have := (frm F m0 + BitVec.ofNat 64 o).isLt
      exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; omega,
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · have ha := h.frm_at (o := o) (by omega)
      exact hB.frame h.pre h.take_off hr hS (by rw [ha]; omega) (by rw [ha]; have := h.hF; omega)
  · obtain ⟨j, hj, he⟩ := inRange_off hin
    exact h.pre.2.2.2.2.2 l hl i hi (he ▸ hsc j hj)

/-- Bytes of the frame are the function's to write. -/
theorem Fn.frm_wr (h : Fn rt S F σ0 take ws rs m0) (hn : o + n ≤ F)
    (hp : InRange (frm F m0 + BitVec.ofNat 64 o) n p) : Wr S ws m0 p := by
  have h1 := h.pre.1.1
  have h2 := h.hF
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  refine .inl ?_
  rw [scratch_iff h1, addr_add, h.frm_at (by omega)]
  omega

/-- A byte of the frame outside a range of it. -/
theorem Fn.frm_off (h : Fn rt S F σ0 take ws rs m0) {o' : Nat} (hn : o + n ≤ F + 8) (ho : o' < F + 8)
    (hd : o' < o ∨ o + n ≤ o') :
    ¬ InRange (frm F m0 + BitVec.ofNat 64 o) n (frm F m0 + BitVec.ofNat 64 o') := fun hp ↦ by
  obtain ⟨i, hi, he⟩ := inRange_off hp
  have := congrArg BitVec.toNat he
  rw [addr_add, h.frm_at ho, h.frm_at (by omega)] at this
  omega

/-- **The address a `ret` pops.** -/
theorem ret_pc {st : MachineState} (hb : E.base 0 = frm F m0)
    (h : WordAt E.mem0 (frm F m0 + BitVec.ofNat 64 F) 8 (retOf m0).toBitVec.toNat)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 F 8).eval E)) : st.pc = retOf m0 := by
  rw [hpc, load_frm hb h]
  exact Int64.ofBitVec_toBitVec _

/-- **The function's return**, giving its blocks. -/
theorem Fn.eff (_h : Fn rt S F σ0 take ws rs m0) (hB : Body rt σ0 take (Wr S ws m0) R m0 σ L m)
    (hR : σ0.live.Perm (take ++ R)) (hL : L.Perm gv) (hW : ∀ p, InBlks ws p → G p)
    (hs : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hd : m.df = false) :
    Eff rt S σ0 σ G take gv m0 m := hB.eff hR hL (fun p hp ↦ hp.imp id (hW p)) hs hd

/-! ## Calls that do not know the runtime -/

/-- A call without an effect. -/
theorem _root_.ProverAsm.Runtime.Topo.Eff.of_noEffect (h : RtPre rt S' σ m1) (hp : NoEffectPost S' m1 m2)
    (hd : m2.df = false) : Eff rt S' σ σ NoG [] [] m1 m2 := by
  obtain ⟨hs, hv⟩ := hp
  have hin : ∀ p, scratch m1 S' p → scratchRet m1 S' p := fun _ ↦ scratch_ret h.1
  refine ⟨⟨⟨hv.1, fun p _ ↦ hv.2 p⟩, rt.inv_frame σ _ _ h.2.1 fun p hp ↦ hs p fun h' ↦ h.2.2.2.1 p (hin p h') hp,
    LiveApart.of_kept h.2.2.1 hv.2, fun p hp ↦ hs p fun h' ↦ hp (.inr (.inl h')), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside h.2.2.2.2.1 hs fun l hl i hi h' ↦ h.2.2.2.2.2 l hl i hi (hin _ h'),
    rfl, rfl⟩,
    fun p hp ↦ .inl hp, fun R hR ↦ ⟨[], hR⟩, fun b hb ↦ (nomatch hb),
    HoleKept.of_sameOutside hs fun p hp ↦ stackOk_mapped h.1 (hin p hp), hd, fun _ hb ↦ .inl hb⟩

/-- `memcpy` into bytes that are not the runtime's. -/
theorem _root_.ProverAsm.Runtime.Topo.Eff.of_memcpy (h : RtPre rt S' σ m1) (hp : UpToScratch S' MemcpyPost m1 m2)
    (hd : m2.df = false) (hc : CallerBytes σ S' m1 (reg m1 .rdi) (reg m1 .rdx).toNat)
    (hg : GotApart (reg m1 .rdi) (reg m1 .rdx).toNat) :
    Eff rt S' σ σ (InRange (reg m1 .rdi) (reg m1 .rdx).toNat) [] [] m1 m2 := by
  obtain ⟨hv, hs⟩ := memcpy_same hp
  have hin : ∀ p, scratch m1 S' p → scratchRet m1 S' p := fun _ ↦ scratch_ret h.1
  have hdst : ∀ p, InRange (reg m1 .rdi) (reg m1 .rdx).toNat p → (m1.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact ⟨hc.1 i hi, (hc.2.2 i hi).1⟩
  refine ⟨⟨⟨hv.1, fun p _ ↦ hv.2 p⟩, rt.inv_frame σ _ _ h.2.1 fun p hp ↦ hs p fun h' ↦ h'.elim (fun h' ↦ h.2.2.2.1 p (hin p h') hp)
      fun h' ↦ (hdst p h').2 hp,
    LiveApart.of_kept h.2.2.1 hv.2, fun p hp ↦ hs p fun h' ↦ hp (h'.elim (fun h' ↦ .inr (.inl h'))
      fun h' ↦ .inr (.inr (.inl (.inl h')))), fun p hp ↦ .inl hp,
    GotSlots.of_sameOutside h.2.2.2.2.1 hs fun l hl i hi h' ↦ h'.elim
      (fun h' ↦ h.2.2.2.2.2 l hl i hi (hin _ h')) fun h' ↦ hg l hl i hi h',
    rfl, rfl⟩,
    fun p hp ↦ .inl hp, fun R hR ↦ ⟨[], hR⟩, fun b hb ↦ (nomatch hb),
    HoleKept.of_sameOutside hs fun p hp ↦ hp.elim (fun hp ↦ stackOk_mapped h.1 (hin p hp)) fun hp ↦ (hdst p hp).1,
    hd, fun _ hb ↦ .inl hb⟩

/-- The runtime's call that takes and gives nothing. -/
theorem _root_.ProverAsm.Runtime.Topo.Eff.of_same (hp : RtPost rt S' σ σ' G m1 m2) (hg : NoGift σ σ' m1)
    (hl : σ'.live = σ.live) (hh : HoleKept m1 m2) (hd : m2.df = false) : Eff rt S' σ σ' G [] [] m1 m2 :=
  ⟨rtPost_mono hp (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp' ↦ (hg p hp').imp id .inl,
    fun R hR ↦ ⟨[], by rw [hl]; exact hR⟩,
    fun b hb ↦ (nomatch hb), hh, hd, fun b hb ↦ .inl (hl ▸ hb)⟩

end

end

end ProverAsm.Runtime.Spawn
