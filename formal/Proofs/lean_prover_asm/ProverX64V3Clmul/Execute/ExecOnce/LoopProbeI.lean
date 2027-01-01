module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopPop
public import ProverX64V3Clmul.Execute.ExecOnce.LoopSlot
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name's pops, and the insert's probe (715 to 735)

- `sub_apart`, `ctl_win`: ranges of two blocks, and of the control bytes;
- `pop_write`: the state with one more pops' word;
- `c715_step`, `c718_step`: the word written, the first group's special bytes tested;
- `ProbI`, `c767_step`, `probe`: the groups without a special byte;
- `c730_step`: the first special byte's bucket.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **At 767**, before group `n + 1` of the insert's probe, the groups up to `n` full. -/
structure ProbI (h : StrHdr) (s : String) (n : Nat) (g : Nat → BitVec 64) : Prop where
  pos : g 150 = BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) n)
  stride : g 151 = BitVec.ofNat 64 (16 * (n + 1))
  win : g 157 = h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) (n + 1))
  full : ∀ n' ≤ n, h.t.firstSpecial (h.t.probeAt (strFoldHash s) n') = none

/-- **At 730**: a group with a special byte, its mask in ghost 143 and its position in 144. -/
def SlotI (h : StrHdr) (s : String) (g : Nat → BitVec 64) : Prop :=
  ∃ P, g 144 = BitVec.ofNat 64 P ∧
    h.t.findInsertSlot (strFoldHash s) = some (h.t.fixup ((P + cz (g 143).toNat) &&& h.t.mask))

/-- **At 735**: the bucket `i` before the fix-up (ghost 145), its control byte (region 12, ghost 146). -/
structure BktI (h : StrHdr) (s : String) (i : Nat) (g : Nat → BitVec 64) : Prop where
  le : i ≤ h.t.mask
  slot : g 145 = BitVec.ofNat 64 i
  win : g 146 = h.ctrl + BitVec.ofNat 64 i
  ins : h.t.findInsertSlot (strFoldHash s) = some (h.t.fixup i)

end

public section

section
variable [Kraken.Labels] {E : Env}

/-- The ghosts a probe's edge keeps: all below 124 but the pops' count. -/
theorem gOf_low {σ : List (Nat × Sym)} (hσ : (σ.all fun q ↦ decide (q.1 = 61 ∨ 124 ≤ q.1)) = true) {j : Nat}
    (hj : j < 124) (h : j ≠ 61) : gOf σ E j = E.vars j :=
  gOf_off (List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp hσ q hq)
    simp only [bne_iff_ne, ne_eq]
    omega)

end

theorem add64_comm (a b : BitVec 64) : BinOp.apply .add .W64 a b = BinOp.apply .add .W64 b a := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

theorem MidG.pop {h : StrHdr} {nS nP : Nat} {g g' : Nat → BitVec 64} (hG : MidG h nS nP g)
    (hk : ∀ i, 56 ≤ i → i ≤ 65 → i ≠ 61 → g' i = g i) (h61 : g' 61 = BitVec.ofNat 64 (nP + 1)) :
    MidG h nS (nP + 1) g' :=
  ⟨(hk 56 (by decide) (by decide) (by decide)).trans hG.g56, (hk 57 (by decide) (by decide) (by decide)).trans hG.g57,
    (hk 58 (by decide) (by decide) (by decide)).trans hG.g58, (hk 59 (by decide) (by decide) (by decide)).trans hG.g59,
    (hk 60 (by decide) (by decide) (by decide)).trans hG.g60, h61,
    (hk 62 (by decide) (by decide) (by decide)).trans hG.g62, (hk 63 (by decide) (by decide) (by decide)).trans hG.g63,
    (hk 64 (by decide) (by decide) (by decide)).trans hG.g64, (hk 65 (by decide) (by decide) (by decide)).trans hG.g65⟩

section
variable [Kraken.Labels] {c : Call} {bl bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d : MachineData} {d' : DataMem} {nS nP : Nat}

/-- **Ranges of two blocks** are apart. -/
theorem sub_apart (hrt : c.fr.RtNow σ' bl d) {X Y : Region} (hX : X ∈ bl) (hY : Y ∈ bl) (hne : X ≠ Y)
    {o n o' n' : Nat} (hn : 0 < n) (hn' : 0 < n') (h1 : o + n ≤ X.2) (h2 : o' + n' ≤ Y.2) :
    Apart (X.1 + BitVec.ofNat 64 o) n (Y.1 + BitVec.ofNat 64 o') n' := by
  have hap := rtNow_apart hrt hX hY hne
  have w1 := (hrt.handed X hX).2.1
  have w2 := (hrt.handed Y hY).2.1
  unfold NoWrap at w1 w2
  have e1 : (X.1 + BitVec.ofNat 64 o).toNat = X.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (Y.1 + BitVec.ofNat 64 o').toNat = Y.1.toNat + o' := toNat_add_ofNat _ _ (by omega)
  unfold Apart at hap ⊢
  rw [e1, e2]
  omega

/-- The table's block. -/
theorem MidOk.tblk (hO : MidOk c bl0 M0 h nS nP tm) :
    (h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)),
      HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16) ∈ HashTable.block 24 h.ctrl h.t.mask :=
  tab_block hO.mask

omit [Kraken.Labels] in
/-- The pops' block with room for a word. -/
theorem pop_slot {np : Nat} (hlt : np < h.p.cap.toNat) :
    (h.p.ptr, 8 * h.p.cap.toNat) ∈ h.p.block 8 ∧ 8 * np + 8 ≤ 8 * h.p.cap.toNat := by
  refine ⟨?_, by omega⟩
  rw [vec_block (n := h.p.cap.toNat) (by omega) (Nat.le_refl _)]
  exact List.mem_singleton_self _

/-- The pops' block is not the table's. -/
theorem MidOk.ne_pt (hO : MidOk c bl0 M0 h nS nP tm) {X Y : Region} (hX : X ∈ h.p.block 8)
    (hY : Y ∈ HashTable.block 24 h.ctrl h.t.mask) : X ≠ Y :=
  (List.nodup_append.mp ((perm_p (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd)).2.2 X hX Y
    (List.mem_append_right _ (List.mem_append_left _ hY))

omit [Kraken.Labels] in
theorem ctrl_addr (ctrl : BitVec 64) (C q : Nat) :
    ctrl - BitVec.ofNat 64 C + BitVec.ofNat 64 (C + q) = ctrl + BitVec.ofNat 64 q := by
  rw [← addr_add, BitVec.sub_add_cancel]

/-- The facts with one more pops' word. -/
theorem MidOk.pop (hO : MidOk c bl0 M0 h nS ps.length tm) (hlt : ps.length < h.p.cap.toNat)
    (h32 : ps.length + 1 < 2 ^ 32) {w : Nat} : MidOk c bl0 M0 h nS (ps ++ [w]).length tm :=
  have e : (ps ++ [w]).length = ps.length + 1 := by rw [List.length_append, List.length_singleton]
  { hO with
    pLe := by rw [e]; exact hlt
    p32 := by rw [e]; exact h32 }

/-- **One more pops' word in memory**, every other held byte kept. -/
theorem pop_write (he : Entry c) (hO : MidOk c bl0 M0 h ss.length ps.length tm) (hlt : ps.length < h.p.cap.toNat)
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d) (hM : StrM c M0 h ss ps d.dmem)
    (hkeep : ∀ a, Held c (h.blocks ++ bl0) a → ¬ InRange (h.p.ptr + BitVec.ofNat 64 (8 * ps.length)) 8 a →
      d'.get? a = d.dmem.get? a) {w : Nat} (hw : WordAt d' (h.p.ptr + BitVec.ofNat 64 (8 * ps.length)) 8 w) :
    StrM c M0 h ss (ps ++ [w]) d' := by
  obtain ⟨hXp, hle⟩ := pop_slot (h := h) hlt
  have hX := mem_p (bl0 := bl0) hXp
  have hnw := (hrt.handed _ hX).2.1
  have hnd := (perm_p (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
  have hoff : ∀ a, Held c (h.s.block 40 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0)) a →
      d'.get? a = d.dmem.get? a := fun a ha ↦
    hkeep a (ha.mono fun _ hY ↦ (perm_p (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hY))
      fun hin ↦ held_off_blk he hrt hX
        (fun _ hY ↦ (perm_p (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hY))
        (fun hY ↦ (List.nodup_append.mp hnd).2.2 _ hXp _ hY rfl) ha (slot_sub hle hin)
  have hp : PopsAt d' h.p.ptr ps := pops_move hM.2.pop fun i hi ↦
    hkeep _ (.inl ⟨_, hX, ProverX64V3Clmul.Hints.inRange_off0 (by show i < 8 * h.p.cap.toNat; omega)⟩)
      (slot_off hnw hle (by omega) (.inl hi))
  exact ⟨hO.held _ _ (fun a ha ↦ hoff a (ha.mono fun _ hY ↦ List.mem_append_right _ (List.mem_append_right _ hY))) hM.1,
    (strs_held hO.sLe).mono (fun _ hY ↦ List.mem_append_left _ hY) _ _ hoff hM.2.str, pops_push hp hw,
    (tab_held hO.rep (fun h0 ↦ absurd h0 hO.mask) hO.key).mono
      (fun _ hY ↦ List.mem_append_right _ (List.mem_append_left _ hY)) _ _ hoff hM.2.tab⟩

end

variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64}
  {st : MachineState} {e p : BitVec 64} {s : String} {v nS nP n i : Nat}

/-- **A word a leaf wrote.** -/
theorem write_word {E : Env} {S : SState} {m : MachineData} (hm : Match E S m) {r sz : Nat} {b : BitVec 64}
    (hb : E.regions[r]? = some (b, sz)) {o n : Nat} (hle : o + n ≤ sz) {x : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (x, i)) (hx : (x.eval E).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (x.eval E).toNat :=
  wordAt_bytes hx fun i hi ↦ by
    rw [addr_add]
    exact write_var_byte hm hb hle hw hi

/-- **`n` control bytes from byte `q`.** -/
theorem ctl_win {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d)
    (hO : MidOk c bl0 M0 h nS nP tm) {q n : Nat} (hq : q + n ≤ h.t.mask + 1 + 16) (hn : 0 < n) :
    NoWrap (h.ctrl + BitVec.ofNat 64 q) n ∧ Mapped d.dmem (h.ctrl + BitVec.ofNat 64 q) n ∧
      ∀ i < n, c.fr.Heapish (h.ctrl + BitVec.ofNat 64 q + BitVec.ofNat 64 i) := by
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (mem_t hO.tblk) (o := HashTable.ctrlOff 24 (h.t.mask + 1) + q) (n := n)
    (by show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16; omega) hn
  simp only [ctrl_addr] at w1 w2 w3
  exact ⟨w1, w2, w3⟩

/-- **715's step**: to the new pops' word (region 12) and the first group (region 13). -/
theorem c715_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hlt : ps.length < h.p.cap.toNat) (hA : AtMid k c D c715 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', g' 141 = h.p.ptr + BitVec.ofNat 64 (8 * ps.length) ∧
      g' 142 = h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0) ∧
      AtMid k c D c718 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  obtain ⟨hXp, hle⟩ := pop_slot (h := h) hlt
  have h141 : gOf σPp (c715.envAt k g st.data) 141 = h.p.ptr + BitVec.ofNat 64 (8 * ps.length) := by
    show BinOp.apply .add .W64 (g 60) (BinOp.apply .mul .W64 (g 61) (BitVec.ofNat 64 8)) = _
    rw [hA.mid.g60, hA.mid.g61]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [mul_ofNat]
  have hpos : BitVec.ofNat 64 (strFoldHash s) &&& BitVec.ofNat 64 h.t.mask =
      BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0) := and_ofNat _ _
  have h142 : gOf σPp (c715.envAt k g st.data) 142 = h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0) := by
    show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (g 99) (g 63)) = _
    rw [hA.mid.g62, hA.mid.g63, hA.new.hash]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hpos]
  have hq := probeAt_le h.t (strFoldHash s) 0
  refine At2.walk hp hA.at' wk715 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, h141, h142, ?_⟩, trivial⟩
  refine hA.edge he hO (mA := []) (mB := [(141, 8), (142, 16)]) rfl rfl rfl rfl rfl rfl (σ := σPp) (by decide) ok_c715
    hm hpc (fun σ' hrt ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt (mem_p hXp) (o := 8 * ps.length) (n := 8) hle (by decide)
    refine fresh_twoW he hl (A := c715) (mA := []) rfl rfl hA.at' (w1 := 141) (n1 := 8) (w2 := 142) (n2 := 16) rfl rfl
      (rs2_gOf (by decide)) (by decide) (by decide) ?_ (by rw [h141]; exact ⟨w1, w2, w3⟩)
      (by rw [h142]; exact ctl_win hrt hO (by omega) (by decide))
    have := sub_apart hrt (mem_p hXp) (mem_t hO.tblk) (hO.ne_pt hXp hO.tblk) (o := 8 * ps.length) (n := 8)
      (o' := HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.probeAt (strFoldHash s) 0) (n' := 16) (by decide) (by decide) hle
      (by show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16; omega)
    simp only [ctrl_addr] at this
    rw [h141, h142]
    exact this
  · simp only [c718, both, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (BitVec.add_zero _).symm
    · exact (add64_comm _ _).trans (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
    · exact (add64_comm _ _).trans (BitVec.add_zero _).symm

omit [Host] in
/-- **A group's bytes in the table.** -/
theorem tgrp_bytes {d : DataMem} (hM : StrM c M0 h ss ps d) {q : Nat} (hq : q ≤ h.t.mask) : ∀ j < 16,
    d.get? (h.ctrl + BitVec.ofNat 64 q + BitVec.ofNat 64 j) = some (h.t.ctrl (q + j)) := fun j hj ↦ by
  rw [addr_add]
  exact hM.2.tab.bytes _ (by unfold HashTable.ctrlLen; omega)

/-- **718's step**: the pops' word written; to the probe (767), or to the first group's special byte (730). -/
theorem c718_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hlt : ps.length < h.p.cap.toNat) (h32 : ps.length + 1 < 2 ^ 32)
    (h141 : g 141 = h.p.ptr + BitVec.ofNat 64 (8 * ps.length))
    (h142 : g 142 = h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0))
    (hA : AtMid k c D c718 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', ProbI h s 0 g' ∧ AtMid k c D c767 g0 g1 bl0 M0 e p s v h ss (ps ++ [0]) g' st') ∨
      ∃ g', SlotI h s g' ∧ AtMid k c D c730 g0 g1 bl0 M0 e p s v h ss (ps ++ [0]) g' st') st := by
  have hP := hA.at'.p
  obtain ⟨k0, k1⟩ := ok_c718
  obtain ⟨m0, m1⟩ := pop_mem
  obtain ⟨hXp, hle⟩ := pop_slot (h := h) hlt
  have hO2 := hO.pop hlt h32 (w := 0)
  have elen : (ps ++ [0]).length = ps.length + 1 := by rw [List.length_append, List.length_singleton]
  obtain ⟨σ1, hrt⟩ := hP.rt
  have hr12 : (c718.envAt k g st.data).regions[12]? = some (g 141, 8) := rfl
  have hr13 : (c718.envAt k g st.data).regions[13]? = some (g 142, 16) := rfl
  have b13 := (Env.base_eq hr13).trans h142
  have hslot := (slot_heap hrt (mem_p (bl0 := bl0) hXp) (o := 8 * ps.length) (n := 8) hle (by decide)).1
  have hwl : WinIn (c718.envAt k g st.data) (h.blocks ++ bl0) [(12, 0, 8)] := fun q hq b sz hb ↦ by
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hb))
    exact ⟨Nat.le_refl _, _, mem_p hXp, 8 * ps.length, h141, hle⟩
  have mem : ∀ {st1 : MachineState} {S : SState}, Match (c718.envAt k g st.data) S st1.data →
      (∀ i < 8, findWrite 12 (0 + i) S.mem = some (.lit 0, i)) →
      (∀ a, Held c (h.blocks ++ bl0) a → ¬ InLim (c718.envAt k g st.data) [(12, 0, 8)] a →
        st1.data.dmem.get? a = st.data.dmem.get? a) → StrM c M0 h ss (ps ++ [0]) st1.data.dmem :=
    fun {st1 S} hm hw hkeep ↦ by
      have w := write_word hm hr12 (by decide) hw (BitVec.isLt _)
      rw [BitVec.add_zero, h141] at w
      exact pop_write he hO hlt hrt hP.mem (fun a ha hn ↦ hkeep a ha fun hl ↦ hn (by
        have := lim_range hr12 (by rw [h141]; exact hslot) hl
        rwa [h141] at this)) w
  have hq := probeAt_le h.t (strFoldHash s) 0
  obtain ⟨f0, f1⟩ := sp_first (E := c718.envAt k g st.data) (r := 13) b13 (tgrp_bytes hP.mem hq)
  have hz := zeroS_eval (E := c718.envAt k g st.data) (M := spS 13) spS_lt
  have hpos : BitVec.ofNat 64 (strFoldHash s) &&& BitVec.ofNat 64 h.t.mask =
      BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0) := and_ofNat _ _
  have hand : (Sym.bin .and .W64 (.var 99) (.var 63)).eval (c718.envAt k g st.data) =
      BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 0) := by
    show BinOp.apply .and .W64 (g 99) (g 63) = _
    rw [hA.mid.g63, hA.new.hash]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact hpos
  have hcnt : (Sym.bin .add .W64 (.var 61) (.lit 1)).eval (c718.envAt k g st.data) =
      BitVec.ofNat 64 (ps.length + 1) := by
    show BinOp.apply .add .W64 (g 61) (BitVec.ofNat 64 1) = _
    rw [hA.mid.g61]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  refine At2.walk hp hA.at' wk718C ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no special byte
    have hR : ((spS 13).eval (c718.envAt k g st.data)).toNat = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hk : ∀ j, j < 124 → j ≠ 61 → gOf σQ0 (c718.envAt k g st.data) j = g j := fun j ↦ gOf_low (by decide)
    have h157 : gOf σQ0 (c718.envAt k g st.data) 157 =
        h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) 1) := by
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
        ((Sym.bin .and .W64 (.var 99) (.var 63)).eval (c718.envAt k g st.data))) (g 63)) = _
      rw [hand, hA.mid.g62, hA.mid.g63]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (16 : Nat) = 16 * (0 + 1) from rfl, probe_next]
    have hB := edge_W he (A := c718) (B := c767) (mA := [(141, 8), (142, 16)]) (mB := [(157, 16)]) rfl rfl rfl rfl
      rfl rfl (σ := σQ0) (by decide) k0 hA.at' hP hm hpc hwl (M' := StrM c M0 h ss (ps ++ [0])) (fun hk ↦ mem hm m0 hk)
      (fun σ' hrt ↦ by
        obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (q := h.t.probeAt (strFoldHash s) 1) (n := 16)
          (by have := probeAt_le h.t (strFoldHash s) 1; omega) (by decide)
        rw [← h157] at w1 w2 w3
        exact fresh_blk he hl (A := c718) (more := [(141, 8), (142, 16)]) rfl rfl hA.at' (w := 157) rfl rfl
          (rs2_gOf (by decide)) (by decide) w1 w2 w3)
      (fun q hq ↦ by
        simp only [c767, both, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact (BitVec.add_zero _).symm
        · exact (add64_comm _ _).trans (BitVec.add_zero _).symm)
    exact .done _ (.inl ⟨_, ⟨(gOf_at rfl).trans hand, rfl, h157, fun n' hn' ↦ by
        obtain rfl := Nat.le_zero.mp hn'
        exact f0 hR⟩,
      hA.new.of fun j hj hj' ↦ hk j hj (by omega), by
        rw [elen]
        exact hA.mid.pop (fun j _ h2 h3 ↦ hk j (by omega) h3) ((gOf_at rfl).trans hcnt), hB⟩)
  · -- a special byte
    have hR : ((spS 13).eval (c718.envAt k g st.data)).toNat ≠ 0 := of_decide_eq_false (hz.symm.trans hc.1)
    have hk : ∀ j, j < 124 → j ≠ 61 → gOf σQ1 (c718.envAt k g st.data) j = g j := fun j ↦ gOf_low (by decide)
    have hB := edge_W he (A := c718) (B := c730) (mA := [(141, 8), (142, 16)]) (mB := []) rfl rfl rfl rfl rfl rfl
      (σ := σQ1) (by decide) k1 hA.at' hP hm hpc hwl (M' := StrM c M0 h ss (ps ++ [0])) (fun hk ↦ mem hm m1 hk)
      (fun _ _ ↦ fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    have h143 : gOf σQ1 (c718.envAt k g st.data) 143 = (spS 13).eval (c718.envAt k g st.data) := gOf_at rfl
    exact .done _ (.inr ⟨_, ⟨_, (gOf_at rfl).trans hand, by
        rw [h143]
        exact slot_of hO.rep (fun n' hn' ↦ absurd hn' (Nat.not_lt_zero _)) (f1 hR).1⟩,
      hA.new.of fun j hj hj' ↦ hk j hj (by omega), by
        rw [elen]
        exact hA.mid.pop (fun j _ h2 h3 ↦ hk j (by omega) h3) ((gOf_at rfl).trans hcnt), hB⟩)

/-- **767's step**: group `n + 1`; to its special byte (730), or on. -/
theorem c767_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hG : ProbI h s n g) (hA : AtMid k c D c767 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', SlotI h s g' ∧ AtMid k c D c730 g0 g1 bl0 M0 e p s v h ss ps g' st') ∨
      ∃ g', ProbI h s (n + 1) g' ∧ AtMid k c D c767 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  have hP := hA.at'.p
  obtain ⟨k0, k1⟩ := ok_c767
  have b12 : (c767.envAt k g st.data).base 12 = h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) (n + 1)) :=
    (Env.base_eq (show (c767.envAt k g st.data).regions[12]? = some (g 157, 16) from rfl)).trans hG.win
  have hq := probeAt_le h.t (strFoldHash s) (n + 1)
  obtain ⟨f0, f1⟩ := sp_first (E := c767.envAt k g st.data) (r := 12) b12 (tgrp_bytes hP.mem hq)
  have hz : (SBool.not (zeroS (spS 12))).eval (c767.envAt k g st.data) =
      !decide (((spS 12).eval (c767.envAt k g st.data)).toNat = 0) := congrArg (!·) (zeroS_eval spS_lt)
  have hps : poS.eval (c767.envAt k g st.data) = BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) (n + 1)) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 151) (g 150)) (g 63) = _
    rw [hG.stride, hG.pos, hA.mid.g63]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact probe_next _ _ _
  refine At2.walk hp hA.at' wk767C ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hR : ((spS 12).eval (c767.envAt k g st.data)).toNat ≠ 0 := fun h0 ↦ by
      have := hz.symm.trans hc.1
      rw [h0] at this
      exact absurd this (by decide)
    refine .done _ (.inl ⟨_, ?_, hA.edge he hO (mA := [(157, 16)]) (mB := []) rfl rfl rfl rfl rfl rfl
      (σ := [(143, spS 12), (144, poS)]) (by decide) k0 hm hpc (fun _ _ ↦ fresh2_none (by decide))
      fun q hq ↦ by cases hq⟩)
    have h143 : gOf [(143, spS 12), (144, poS)] (c767.envAt k g st.data) 143 =
        (spS 12).eval (c767.envAt k g st.data) := gOf_at rfl
    refine ⟨_, (gOf_at rfl).trans hps, ?_⟩
    rw [h143]
    exact slot_of hO.rep (fun n' hn' ↦ hG.full n' (by omega)) (f1 hR).1
  · have hR : ((spS 12).eval (c767.envAt k g st.data)).toNat = 0 := by
      have := hz.symm.trans hc.1
      simpa using this
    have h151 : (Sym.bin .add .W64 (.lit 16) (.var 151)).eval (c767.envAt k g st.data) =
        BitVec.ofNat 64 (16 * (n + 1 + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 151) = _
      rw [hG.stride]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
      exact congrArg _ (by omega)
    set σ : List (Nat × Sym) := [(150, poS), (151, .bin .add .W64 (.lit 16) (.var 151)),
      (157, .bin .add .W64 (.var 62) (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 16) (.var 151)) poS)
        (.var 63)))] with hσ
    have h157 : gOf σ (c767.envAt k g st.data) 157 =
        h.ctrl + BitVec.ofNat 64 (h.t.probeAt (strFoldHash s) (n + 1 + 1)) := by
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .and .W64 (BinOp.apply .add .W64
        ((Sym.bin .add .W64 (.lit 16) (.var 151)).eval (c767.envAt k g st.data))
        (poS.eval (c767.envAt k g st.data))) (g 63)) = _
      rw [h151, hps, hA.mid.g62, hA.mid.g63]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [probe_next]
    refine .done _ (.inr ⟨_, ⟨(gOf_at rfl).trans hps, (gOf_at rfl).trans h151, h157, fun n' hn' ↦ ?_⟩,
      hA.edge he hO (mA := [(157, 16)]) (mB := [(157, 16)]) rfl rfl rfl rfl rfl rfl (σ := σ) (by decide) k1 hm hpc
        (fun σ' hrt ↦ ?_) fun q hq ↦ ?_⟩)
    · rcases Nat.lt_or_ge n n' with h1 | h1
      · obtain rfl : n' = n + 1 := by omega
        exact f0 hR
      · exact hG.full n' h1
    · obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (q := h.t.probeAt (strFoldHash s) (n + 1 + 1)) (n := 16)
        (by have := probeAt_le h.t (strFoldHash s) (n + 1 + 1); omega) (by decide)
      rw [← h157] at w1 w2 w3
      exact fresh_blk he hl (A := c767) (more := [(157, 16)]) rfl rfl hA.at' (w := 157) rfl rfl
        (rs2_gOf (by decide)) (by decide) w1 w2 w3
    · simp only [c767, both, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact (BitVec.add_zero _).symm
      · exact (add64_comm _ _).trans (BitVec.add_zero _).symm

/-- **The insert's probe**, to the first group with a special byte (730). -/
theorem probe (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm) :
    ∀ (r n : Nat) (g : Nat → BitVec 64) (st : MachineState), h.t.mask ≤ n + r → ProbI h s n g →
      AtMid k c D c767 g0 g1 bl0 M0 e p s v h ss ps g st →
      Eventually (step1 Host.exe) (fun st' ↦
        ∃ g', SlotI h s g' ∧ AtMid k c D c730 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  intro r
  induction r with
  | zero => exact fun n g st hr hG _ ↦ absurd (more_groups hO.rep hG.full) (by omega)
  | succ r ih =>
    exact fun n g st hr hG hA ↦ (c767_step hp he hl hO hG hA).bind fun st1 h1 ↦
      h1.elim (fun h1 ↦ .done _ h1) fun ⟨g', hG', hA'⟩ ↦ ih (n + 1) g' st1 (by omega) hG' hA'

/-- **730's step**: the special byte's bucket. -/
theorem c730_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hG : SlotI h s g) (hA : AtMid k c D c730 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ i g', BktI h s i g' ∧ AtMid k c D c735 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  obtain ⟨P, h144, hs⟩ := hG
  have hi : (P + cz (g 143).toNat) &&& h.t.mask ≤ h.t.mask := Nat.and_le_right
  have h145 : slS.eval (c730.envAt k g st.data) = BitVec.ofNat 64 ((P + cz (g 143).toNat) &&& h.t.mask) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 144)
      ((Sym.un .ctz .W32 (.var 143)).eval (c730.envAt k g st.data))) (g 63) = _
    rw [eval_cz, h144, hA.mid.g63]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact and_ofNat _ _
  have h146 : gOf σSl (c730.envAt k g st.data) 146 =
      h.ctrl + BitVec.ofNat 64 ((P + cz (g 143).toNat) &&& h.t.mask) := by
    show BinOp.apply .add .W64 (g 62) (slS.eval (c730.envAt k g st.data)) = _
    rw [h145, hA.mid.g62]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine At2.walk hp hA.at' wk730 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ ⟨_, _, ⟨hi, (gOf_at rfl).trans h145, h146, hs⟩, hA.edge he hO (mA := []) (mB := [(146, 1)]) rfl rfl rfl rfl
      rfl rfl (σ := σSl) (by decide) ok_c730 hm hpc (fun σ' hrt ↦ ?_) fun q hq ↦ ?_⟩, trivial⟩
  · obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (n := 1) (Nat.le_trans (Nat.add_le_add_right hi 1) (by omega)) (by decide)
    rw [← h146] at w1 w2 w3
    exact fresh_blk he hl (A := c730) (more := []) rfl rfl hA.at' (w := 146) rfl rfl (rs2_gOf (by decide))
      (by decide) w1 w2 w3
  · simp only [c735, both, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (BitVec.add_zero _).symm
    · exact (add64_comm _ _).trans (BitVec.add_zero _).symm

#guard_axioms c718_step
#guard_axioms probe
#guard_axioms c730_step

end

end ProverX64V3Clmul.Execute.ExecOnce
