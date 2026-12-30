module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.PushStep

/-!
# `next` (x86-64): the insert slot

- `slot_eval`, `ctz_eval`: a group's lowest special byte. `load_ctrl`: a control byte's window.
- `at_slotHit`, `at_slotNext`: into a group with special bytes, or the next group. `s_slot0` (`17`), `s_slotNext` (`18`).
- `s_slotHit` (`19`), `s_fixup` (`20`), `s_fixByte` (`21`): the insert slot.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable h2 ctrlEmpty bucketAt)
open ProverX64V3Clmul.Pool.Fixups (byteV and_mask_mod)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {E : Env}

theorem ctz_eval {m : Sym} : (Sym.un .ctz .W32 m).eval E = BitVec.ofNat 64 (lowB (m.eval E).toNat) := by
  have hlow : low .W32 (m.eval E) = BitVec.ofNat 32 (m.eval E).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, BitVec.toNat_ofNat]
  simp only [Sym.eval, UnOp.apply, hlow]
  apply BitVec.eq_of_toNat_eq
  unfold lowB
  rw [toNat_ext, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))).symm

/-- **The lowest special byte's address.** -/
theorem slot_eval {a p m kk : Sym} {ctrl : BitVec 64} {pos mask : Nat} (ha : a.eval E = ctrl) (hp : p.eval E = BitVec.ofNat 64 pos)
    (hk : kk.eval E = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64) :
    (Sym.bin .add .W64 a (.bin .and .W64 (.bin .add .W64 p (.un .ctz .W32 m)) kk)).eval E =
      ctrl + BitVec.ofNat 64 ((pos + lowB (m.eval E).toNat) &&& mask) := by
  have hc := ctz_eval (E := E) (m := m)
  generalize Sym.un .ctz .W32 m = z at *
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hp, hk, hc]
  rw [and_mask_eq hlt, ← BitVec.ofNat_add, BitVec.toNat_ofNat, and_mask_mod hlt]

omit [Kraken.Labels] in
theorem sum_next {t : RawTable String Nat} {h n : Nat} (hlt : t.mask < 2 ^ 64) :
    (BitVec.ofNat 64 (16 * (n + 1)) + BitVec.ofNat 64 (t.probeAt h n)).toNat &&& t.mask = t.probeAt h (n + 1) := by
  rw [← pos_next hlt, ← BitVec.add_assoc, ← BitVec.ofNat_add 16, show 16 * (n + 1) = 16 + 16 * n by omega]

/-- **The next group's address.** -/
theorem next_eval {t : RawTable String Nat} {h n : Nat} {a p kk : Sym} {ctrl : BitVec 64} (ha : a.eval E = ctrl)
    (hk : kk.eval E = BitVec.ofNat 64 t.mask) (hlt : t.mask < 2 ^ 64)
    (hp : p.eval E = BitVec.ofNat 64 (16 * (n + 1)) + BitVec.ofNat 64 (t.probeAt h n)) :
    (groupAt a p kk).eval E = ctrl + BitVec.ofNat 64 (t.probeAt h (n + 1)) := by
  rw [group_eval ha hp hk hlt, sum_next hlt]

theorem align_eval {r : Nat} {b : BitVec 64} (hb : E.base r = b) (ha : b.toNat % 16 = 0) :
    ((alignFact r 16).1.eval E).toNat < (alignFact r 16).2 := by
  show ((Sym.bin .and .W64 (.ptr r 0) (.lit 15)).eval E).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A byte read by a load of one byte. -/
theorem load_ctrl {r : Nat} {x : UInt8} (h : E.mem0.get? (E.base r) = some x) : E.load r 0 1 = BitVec.ofNat 64 x.toNat :=
  load_word (wordAt_of_digits (UInt8.toNat_lt x) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, BitVec.add_zero, h]
    simp)

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st st' : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {s : String} {hn : VecHdr} {ctrl : BitVec 64} {t : RawTable String Nat}

omit [Host] in
theorem InsS.mask0 [Kraken.Labels] {d : MachineData} {vn : List (String × Nat)} (h : InsS c cur g d s hn vn ctrl t) : t.mask ≠ 0 :=
  fun h0 ↦ by have := (h.st.rep.empty h0).2.1; have := h.room; omega

omit [Host] in
/-- **Control bytes** are in the table's block. -/
theorem ctrl_win [Kraken.Labels] {d : DataMem} {vn : List (String × Nat)} {tm : String → Option Nat} (h : St c cur d hn vn ctrl t tm)
    (h0 : t.mask ≠ 0) {j n : Nat} (hj : j + n ≤ t.mask + 17) (hn' : 0 < n) {B : Cut2} {r : Nat} (hr : r ∈ B.born) :
    c.x.Win cur B r (ctrl + BitVec.ofNat 64 j) n ∧ Mapped d (ctrl + BitVec.ofNat 64 j) n ∧ NoWrap (ctrl + BitVec.ofNat 64 j) n := by
  obtain ⟨hm, hN, -⟩ := h.blk h0
  have hw := hN.ctrl_in (j := j) (n := n) (by omega) hj
  exact ⟨win_blk hm hw hr, Within.mapped hw (h.held.own _ hm).1, Within.noWrap hw (h.held.own _ hm).2.1⟩

/-- **Into a group with special bytes.** -/
theorem at_slotHit (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + slotHit.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A slotHit 7 S lim0 = true) {vn : List (String × Nat)} (hvn : vn = c.names ++ [(s, 0)])
    (hI : InsS c cur g st.data s hn vn ctrl t) (hg : ∀ j < 38, gOf σ (A.envAt k g st.data) j = g j)
    (h49 : gOf σ (A.envAt k g st.data) 49 = BitVec.ofNat 64 c.names.length) (hT : TblG (gOf σ (A.envAt k g st.data)) t ctrl) {n : Nat}
    (hn' : n < t.mask + 1) (h50 : gOf σ (A.envAt k g st.data) 50 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n))
    (hb : SpecM t (t.probeAt (strFoldHash s) n) (gOf σ (A.envAt k g st.data) 52).toNat)
    (hz : (gOf σ (A.envAt k g st.data) 52).toNat ≠ 0) (h66 : gOf σ (A.envAt k g st.data) 66 = ctrl +
      BitVec.ofNat 64 ((t.probeAt (strFoldHash s) n + lowB (gOf σ (A.envAt k g st.data) 52).toNat) &&& t.mask))
    (hE : ∀ n' < n, t.firstSpecial (t.probeAt (strFoldHash s) n') = none) :
    ∃ g', c.x.At k cur (node 19) (fact c cur 19) g' st' := by
  subst hvn
  have hI' := hI.leaf he hA hrs hm (edgeOk2_within hok) (g' := gOf σ (A.envAt k g st.data)) fun j hj ↦ hg j (by omega)
  have hle : (t.probeAt (strFoldHash s) n + lowB (gOf σ (A.envAt k g st.data) 52).toNat) &&& t.mask ≤ t.mask := Nat.and_le_right
  obtain ⟨w1, w2, w3⟩ := ctrl_win hI'.st hI.mask0 (j := _) (n := 1) (Nat.le_trans (Nat.add_le_add_right hle 1) (by omega)) (by decide)
    (B := slotHit) (r := 7) (by decide)
  refine ⟨_, step1 (B := slotHit) (P' := fact c cur 19) he rfl (by decide) rfl
    (al := [(.bin .add .W64 (.var 38) (matchOf (.var 50) (.var 52)), 7, 0)]) rfl hA hm hpc hok hI'.base.bg hI'.st.held.own (by decide)
    (h66 ▸ w1) (h66 ▸ w2) (h66 ▸ w3) (fun q hq ↦ ?_)
    ⟨s, n, hn, ctrl, t, hI', h49, hT, hn', h50, hb.1, Nat.pos_of_ne_zero hz, fun b hb' ↦ ?_, hE⟩⟩
  · obtain rfl := List.mem_singleton.mp hq
    rw [base7 (B := slotHit) (gh := 66) (n := 1) (tl := []) rfl, h66]
    exact (slot_eval (E := slotHit.envAt k (gOf σ (A.envAt k g st.data)) st'.data) (a := .var 38) (p := .var 50) (m := .var 52) (kk := .var 39) hT.1 h50 hT.2
      hI.st.maskLt).trans (BitVec.add_zero _).symm
  · rw [hb.2 b]
    simp [hb']

/-- **Into the next group** of the insert's probe. -/
theorem at_slotNext (he : c.Entry) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)} (hrs : A.rs = baseRs ++ mA) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + slotNext.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A slotNext 7 S lim0 = true) {vn : List (String × Nat)} (hvn : vn = c.names ++ [(s, 0)])
    (hI : InsS c cur g st.data s hn vn ctrl t) (hg : ∀ j < 38, gOf σ (A.envAt k g st.data) j = g j)
    (h49 : gOf σ (A.envAt k g st.data) 49 = BitVec.ofNat 64 c.names.length) (hT : TblG (gOf σ (A.envAt k g st.data)) t ctrl) {n : Nat}
    (h50 : gOf σ (A.envAt k g st.data) 50 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n))
    (h51 : gOf σ (A.envAt k g st.data) 51 = BitVec.ofNat 64 (16 * (n + 1)))
    (h65 : gOf σ (A.envAt k g st.data) 65 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)))
    (hE : ∀ n' < n + 1, t.firstSpecial (t.probeAt (strFoldHash s) n') = none) :
    ∃ g', c.x.At k cur (node 18) (fact c cur 18) g' st' ∧ (g' 51).toNat / 16 = n + 1 := by
  subst hvn
  have hI' := hI.leaf he hA hrs hm (edgeOk2_within hok) (g' := gOf σ (A.envAt k g st.data)) fun j hj ↦ hg j (by omega)
  have hlt := slot_more hI.st.rep hI.st.noDel hE
  have hsm := hI.st.small
  obtain ⟨w1, w2, w3⟩ := grp_win hI'.st hI.mask0 (t.probeAt_le (strFoldHash s) (n + 1)) (B := slotNext) (r := 7) (by decide)
  refine ⟨_, step1 (B := slotNext) (P' := fact c cur 18) he rfl (by decide) rfl
    (al := [(groupAt (.var 38) (.bin .add .W64 (.var 51) (.var 50)) (.var 39), 7, 0)]) rfl hA hm hpc hok hI'.base.bg hI'.st.held.own
    (by decide) (h65 ▸ w1) (h65 ▸ w2) (h65 ▸ w3) (fun q hq ↦ ?_)
    ⟨s, n + 1, hn, ctrl, t, hI', h49, hT, by omega, hlt, h50, h51, hE⟩, by rw [toNat_of_ofNat h51 (by omega)]; omega⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [base7 (B := slotNext) (gh := 65) (n := 16) (tl := []) rfl, h65]
  exact (next_eval (E := slotNext.envAt k (gOf σ (A.envAt k g st.data)) st'.data) (a := .var 38) (kk := .var 39) (p := .bin .add .W64 (.var 51) (.var 50)) hT.1 hT.2
    hI.st.maskLt (by
      show BinOp.apply .add .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact congr (congrArg _ h51) h50)).trans (BitVec.add_zero _).symm

/-- **At the store**: the slot `I` in ghost 53, its old byte in 54, its address in 68. -/
theorem at_store (he : c.Entry) (hA : c.x.At k cur A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + store.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A store 7 S lim0 = true) (hI : InsS c cur (gOf σ (A.envAt k g st.data)) st'.data s hn (c.names ++ [(s, 0)]) ctrl t)
    (h49 : gOf σ (A.envAt k g st.data) 49 = BitVec.ofNat 64 c.names.length) (hT : TblG (gOf σ (A.envAt k g st.data)) t ctrl) {I : Nat}
    (h53 : gOf σ (A.envAt k g st.data) 53 = BitVec.ofNat 64 I) (h54 : gOf σ (A.envAt k g st.data) 54 = BitVec.ofNat 64 (t.ctrl I).toNat)
    (h68 : gOf σ (A.envAt k g st.data) 68 = ctrl + BitVec.ofNat 64 I) (hs : t.findInsertSlot (strFoldHash s) = some I) :
    c.x.At k cur (node 22) (fact c cur 22) (gOf σ (A.envAt k g st.data)) st' := by
  have hle := (hI.st.rep.findInsertSlot_spec hs).1
  have t53 := toNat_of_ofNat h53 (Nat.lt_of_le_of_lt hle hI.st.maskLt)
  obtain ⟨w1, w2, w3⟩ := ctrl_win hI.st hI.mask0 (j := I) (n := 1) (by omega) (by decide) (B := store) (r := 7) (by decide)
  refine step1 (B := store) (P' := fact c cur 22) he rfl (by decide) rfl (al := [(.bin .add .W64 (.var 38) (.var 53), 7, 0)]) rfl hA hm hpc
    hok hI.base.bg hI.st.held.own (by decide) (h68 ▸ w1) (h68 ▸ w2) (h68 ▸ w3) (fun q hq ↦ ?_)
    ⟨s, hn, ctrl, t, hI, h49, hT, by rw [t53]; exact hs, by rw [t53]; exact h54⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [base7 (B := store) (gh := 68) (n := 1) (tl := []) rfl, h68]
  show BinOp.apply .add .W64 (gOf σ (A.envAt k g st.data) 38) (gOf σ (A.envAt k g st.data) 53) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hT.1, h53]
  exact (BitVec.add_zero _).symm

/-- **The insert's first group** (`17`). -/
theorem s_slot0 (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 17) (fact c cur 17) g st) : Goal rt k c cur 17 g st := by
  replace hA : c.x.At k cur slot0 (fact c cur 17) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, h49, -⟩ := hA.at2.p
  have hst := hI.st
  have hlt := hst.maskLt
  have b4 := Env.base_eq (base_at (B := slot0) (more := [(64, 16)]) rfl hI.base.bg k st.data (r := 4) (by decide) rfl)
  have l0 : (Sym.load 4 0 8).eval (slot0.envAt k g st.data) = ctrl := load_wordAt' (by rw [b4, BitVec.add_zero]; exact hst.tbl.ptr)
  have l8 : (Sym.load 4 8 8).eval (slot0.envAt k g st.data) = BitVec.ofNat 64 t.mask := load_word (by rw [b4]; exact hst.tbl.mask)
  have hpe : (Sym.bin .and .W64 (.var 36) (.load 4 8 8)).eval (slot0.envAt k g st.data) =
      BitVec.ofNat 64 (t.probeAt (strFoldHash s) 0) := by
    show BinOp.apply .and .W64 (g 36) ((Sym.load 4 8 8).eval (slot0.envAt k g st.data)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [l8, and_mask_eq hlt, hI.g36, toNat_of_ofNat rfl (strFoldHash_lt s)]
    rfl
  have h7 : (slot0.envAt k g st.data).base 7 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) 0) := by
    have h1 := alias_of hA (x := groupAt (.load 4 0 8) (.var 36) (.load 4 8 8)) (o := 0) (by decide)
    rw [group_eval (E := slot0.envAt k g st.data) (a := .load 4 0 8) (p := .var 36) (m := .load 4 8 8) l0 hI.g36 l8 hlt,
      toNat_of_ofNat rfl (strFoldHash_lt s)] at h1
    exact (h1.trans (BitVec.add_zero _)).symm
  have hby := group_bytes hst (E := slot0.envAt k g st.data) rfl h7 (t.probeAt_le _ 0)
  have hsp : SpecM t (t.probeAt (strFoldHash s) 0) ((specT (.load 7 0 8) (.load 7 8 8)).eval (slot0.envAt k g st.data)).toNat :=
    spec_bits hby
  have hZ := isZ32_eval hsp.1
  refine hA.walk hp vSlot0 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz := of_decide_eq_true (hZ.symm.trans hc.1)
    rw [hz] at hsp
    have h51 : gOf σSlotFirstNext (slot0.envAt k g st.data) 51 = BitVec.ofNat 64 (16 * (0 + 1)) := rfl
    have h65 : gOf σSlotFirstNext (slot0.envAt k g st.data) 65 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) (0 + 1)) :=
      next_eval (E := slot0.envAt k g st.data) (a := .load 4 0 8) (kk := .load 4 8 8)
        (p := .bin .add .W64 (.lit 16) (.bin .and .W64 (.var 36) (.load 4 8 8))) l0 l8 hlt (by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((Sym.bin .and .W64 (.var 36) (.load 4 8 8)).eval (slot0.envAt k g st.data)) = _
          rw [hpe]
          simp only [BinOp.apply, low_W64, ext_W64])
    obtain ⟨g', h, -⟩ := at_slotNext (mA := [(64, 16)]) he hA rfl hm hpc ok_slot0.1 rfl hI (fun j hj ↦ gOf_lt (m := 38) (by decide) hj _)
      h49 ⟨l0, l8⟩ hpe h51 h65 fun n' hn' ↦ by rw [show n' = 0 by omega]; exact fs_none hsp
    exact Goal.to (j' := 18) h μ_slot0n
  · have hz := of_decide_eq_false (hZ.symm.trans hc.1)
    obtain ⟨g', h⟩ := at_slotHit (mA := [(64, 16)]) he hA rfl hm hpc ok_slot0.2 rfl hI (fun j hj ↦ gOf_lt (m := 38) (by decide) hj _)
      h49 ⟨l0, l8⟩ (n := 0) (Nat.succ_pos _) hpe hsp hz (slot_eval (E := slot0.envAt k g st.data) (a := .load 4 0 8) (kk := .load 4 8 8)
        (m := specT (.load 7 0 8) (.load 7 8 8)) l0 hpe l8 hlt) fun n' hn' ↦ absurd hn' (Nat.not_lt_zero _)
    exact Goal.to (j' := 19) h μ_slotHit.2.1

/-- **A later group** of the insert's probe (`18`). -/
theorem s_slotNext (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 18) (fact c cur 18) g st) : Goal rt k c cur 18 g st := by
  replace hA : c.x.At k cur slotNext (fact c cur 18) g st := hA
  obtain ⟨s, n, hn, ctrl, t, hI, h49, hT, h1, hlt', h50, h51, hE⟩ := hA.at2.p
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h50
  have hst := hI.st
  have hlt := hst.maskLt
  have hsm := hst.small
  have hsum : (Sym.bin .add .W64 (.var 51) (.var 50)).eval (slotNext.envAt k g st.data) =
      BitVec.ofNat 64 (16 * (n + 1)) + BitVec.ofNat 64 (t.probeAt (strFoldHash s) n) := by
    show BinOp.apply .add .W64 (g 51) (g 50) = _
    simp only [BinOp.apply, low_W64, ext_W64, h50, h51]
  have h7 : (slotNext.envAt k g st.data).base 7 = ctrl + BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := by
    have h1 := alias_of hA (x := groupAt (.var 38) (.bin .add .W64 (.var 51) (.var 50)) (.var 39)) (o := 0) (by decide)
    rw [next_eval (E := slotNext.envAt k g st.data) (a := .var 38) (kk := .var 39) hT.1 hT.2 hlt hsum] at h1
    exact (h1.trans (BitVec.add_zero _)).symm
  have hpe : (Sym.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39)).eval (slotNext.envAt k g st.data) =
      BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n + 1)) := by
    show BinOp.apply .and .W64 ((Sym.bin .add .W64 (.var 51) (.var 50)).eval (slotNext.envAt k g st.data)) (g 39) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hsum, hT.2, and_mask_eq hlt, sum_next hlt]
  have hby := group_bytes hst (E := slotNext.envAt k g st.data) rfl h7 (t.probeAt_le _ (n + 1))
  have hsp : SpecM t (t.probeAt (strFoldHash s) (n + 1)) ((specT (.load 7 0 8) (.load 7 8 8)).eval (slotNext.envAt k g st.data)).toNat :=
    spec_bits hby
  have hZ := isZ32_eval hsp.1
  refine hA.walk hp vSlotNext ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz := hc.1
    simp only at hz
    rw [eval_not, Bool.not_eq_true'] at hz
    obtain ⟨g', h⟩ := at_slotHit (mA := [(65, 16)]) he hA rfl hm hpc ok_slotNext.1 rfl hI (fun j hj ↦ gOf_lt (m := 38) (by decide) hj _)
      h49 hT hlt' hpe hsp (of_decide_eq_false (hZ.symm.trans hz)) (slot_eval (E := slotNext.envAt k g st.data) (a := .var 38)
        (kk := .var 39) (m := specT (.load 7 0 8) (.load 7 8 8)) hT.1 hpe hT.2 hlt) hE
    exact Goal.to (j' := 19) h μ_slotHit.1
  · have hz := hc.1
    simp only at hz
    rw [eval_not, Bool.not_eq_false'] at hz
    rw [of_decide_eq_true (hZ.symm.trans hz)] at hsp
    have e51 : (Sym.bin .add .W64 (.lit 16) (.var 51)).eval (slotNext.envAt k g st.data) = BitVec.ofNat 64 (16 * (n + 1 + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 51) = _
      simp only [BinOp.apply, low_W64, ext_W64, h51]
      rw [← BitVec.ofNat_add, show 16 + 16 * (n + 1) = 16 * (n + 1 + 1) by omega]
    obtain ⟨g', h, hw⟩ := at_slotNext (mA := [(65, 16)]) he hA rfl hm hpc ok_slotNext.2 rfl hI
      (fun j hj ↦ gOf_lt (m := 38) (by decide) hj _) h49 hT hpe e51 (next_eval (E := slotNext.envAt k g st.data) (a := .var 38)
        (kk := .var 39) (p := .bin .add .W64 (.bin .add .W64 (.lit 16) (.var 51)) (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50))
          (.var 39))) hT.1 hT.2 hlt (by
            show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.lit 16) (.var 51)).eval (slotNext.envAt k g st.data))
              ((Sym.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39)).eval (slotNext.envAt k g st.data)) = _
            rw [e51, hpe]
            simp only [BinOp.apply, low_W64, ext_W64])) fun n' hn' ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn' with h' | rfl
        · exact hE n' h'
        · exact fs_none hsp
    exact Goal.to (j' := 18) h (μ_slotNext (by rw [hw, toNat_of_ofNat h51 (by omega)]; omega))

/-- **The slot found** (`19`): it is the insert slot, or it needs the fix-up. -/
theorem s_slotHit (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 19) (fact c cur 19) g st) : Goal rt k c cur 19 g st := by
  replace hA : c.x.At k cur slotHit (fact c cur 19) g st := hA
  obtain ⟨s, n, hn, ctrl, t, hI, h49, hT, hnlt, h50, h52, h0, hbit, hE⟩ := hA.at2.p
  have hst := hI.st
  have hlt := hst.maskLt
  have hsp : SpecM t (t.probeAt (strFoldHash s) n) (g 52).toNat := ⟨h52, fun b ↦ by
    by_cases hb : b < 16
    · rw [Bool.eq_iff_iff, hbit b hb]
      simp [hb]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h52 (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hb]⟩
  have hfs := (fs_some hsp (Nat.pos_iff_ne_zero.mp h0)).1
  have hsl : t.slotFrom (t.mask + 1) (strFoldHash s &&& t.mask) 0 =
      some ((t.probeAt (strFoldHash s) n + lowB (g 52).toNat) &&& t.mask) :=
    slot_found hfs hE (t.mask + 1) 0 (Nat.zero_le _) (by omega)
  have hme := match_eval (E := slotHit.envAt k g st.data) (p := .var 50) (m := .var 52) (R := (g 52).toNat) h50
    (by show g 52 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hT.2 hlt
  have h7 := alias_of hA (x := .bin .add .W64 (.var 38) (matchOf (.var 50) (.var 52))) (o := 0) (by decide)
  replace h7 := ((slot_eval (E := slotHit.envAt k g st.data) (a := .var 38) (p := .var 50) (m := .var 52) (kk := .var 39) hT.1 h50 hT.2
    hlt).symm.trans (h7.trans (BitVec.add_zero _))).symm
  have hle : (t.probeAt (strFoldHash s) n + lowB (g 52).toNat) &&& t.mask ≤ t.mask := Nat.and_le_right
  change (slotHit.envAt k g st.data).base 7 = ctrl + BitVec.ofNat 64 ((t.probeAt (strFoldHash s) n + lowB (g 52).toNat) &&& t.mask) at h7
  generalize (t.probeAt (strFoldHash s) n + lowB (g 52).toNat) &&& t.mask = I at *
  obtain ⟨hf, hbt⟩ := full_eval (E := slotHit.envAt k g st.data) (x := t.ctrl I) (load_ctrl (by
    rw [h7]; exact hst.tbl.ctrlBytes I (by unfold HashTable.ctrlLen; omega)))
  refine hA.walk hp vSlotHit ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the fix-up
    have hfull : t.Full I := of_decide_eq_true (hf.symm.trans hc.1)
    have hI' := hI.leaf he hA (mA := [(66, 1)]) rfl hm (edgeOk2_within ok_slotHit.1) (g' := gOf σFixup (slotHit.envAt k g st.data))
      fun j hj ↦ gOf_lt (m := 38) (by decide) (by omega) _
    have e67 : gOf σFixup (slotHit.envAt k g st.data) 67 = ctrl := hT.1
    obtain ⟨w1, w2, w3⟩ := grp_win hI'.st hI.mask0 (Nat.zero_le t.mask) (B := fixup) (r := 7) (by decide)
    rw [BitVec.add_zero] at w1 w2 w3
    have hpc : st'.pc = Host.addrOf (k + fixup.i) := hpc
    exact Goal.to (j' := 20) (stepN (B := fixup) (mB := [(67, 16)]) (ext := [alignFact 7 16]) (al := [(.var 38, 7, 0)]) (P' := fact c cur 20)
      he rfl (by decide) rfl rfl hA hm hpc ok_slotHit.1 hI'.base.bg hI'.st.held.own (fun j gh n' h ↦ by
        match j, h with
        | 0, h => cases h; exact ⟨e67 ▸ w1, e67 ▸ w2, e67 ▸ w3, by decide⟩
        | _ + 1, h => simp at h) (fun j j2 hne gh n' gh2 n2 h h2 ↦ by
        match j, j2, h, h2 with
        | 0, 0, _, _ => exact absurd rfl hne
        | _ + 1, _, h, _ => simp at h
        | 0, _ + 1, _, h => simp at h) (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        rw [base7 (B := fixup) (gh := 67) (n := 16) (tl := []) rfl, e67]
        exact hT.1.trans (BitVec.add_zero _).symm) (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        exact align_eval (b := ctrl) ((base7 (B := fixup) (gh := 67) (n := 16) (tl := []) rfl _ _ _).trans e67) hst.tbl.align)
      ⟨s, hn, ctrl, t, hI', h49, hT, I, hsl, hfull⟩) μ_slotHit.2.2.1
  · have hfull : ¬ t.Full I := of_decide_eq_false (hf.symm.trans hc.1)
    have hI' := hI.leaf he hA (mA := [(66, 1)]) rfl hm (edgeOk2_within ok_slotHit.2) (g' := gOf σStore (slotHit.envAt k g st.data))
      fun j hj ↦ gOf_lt (m := 38) (by decide) (by omega) _
    have hpc : st'.pc = Host.addrOf (k + store.i) := hpc
    refine Goal.to (j' := 22) (at_store he hA hm hpc ok_slotHit.2 hI' h49 hT (I := I) hme hbt ?_ ?_) μ_slotHit.2.2.2
    · show BinOp.apply .add .W64 (g 38) ((matchOf (.var 50) (.var 52)).eval (slotHit.envAt k g st.data)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hme, hT.1]
    · unfold RawTable.findInsertSlot RawTable.fixup
      rw [hsl]
      simp [hfull]

/-- **The fix-up's group** (`20`): the first one's lowest special byte. -/
theorem s_fixup (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 20) (fact c cur 20) g st) : Goal rt k c cur 20 g st := by
  replace hA : c.x.At k cur fixup (fact c cur 20) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, h49, hT, i, hs, hf⟩ := hA.at2.p
  have hst := hI.st
  have h7 : (fixup.envAt k g st.data).base 7 = ctrl + BitVec.ofNat 64 0 := by
    have h1 := alias_of hA (x := .var 38) (o := 0) (by decide)
    exact (h1.symm.trans hT.1).trans (BitVec.add_zero _).symm |> fun h ↦ by rwa [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at h
  have hby := group_bytes hst (E := fixup.envAt k g st.data) rfl h7 (Nat.zero_le _)
  have hsp : SpecM t 0 ((specT (.load 7 0 8) (.load 7 8 8)).eval (fixup.envAt k g st.data)).toNat := spec_bits hby
  obtain ⟨j, hj⟩ := fix_some hst.rep hs hf
  have hz : ((specT (.load 7 0 8) (.load 7 8 8)).eval (fixup.envAt k g st.data)).toNat ≠ 0 := fun h ↦ by
    rw [h] at hsp
    rw [fs_none hsp] at hj
    cases hj
  obtain ⟨h1, h2'⟩ := fs_some hsp hz
  have hc := ctz_eval (E := fixup.envAt k g st.data) (m := specT (.load 7 0 8) (.load 7 8 8))
  generalize ((specT (.load 7 0 8) (.load 7 8 8)).eval (fixup.envAt k g st.data)).toNat = R at *
  have hin : t.findInsertSlot (strFoldHash s) = some (lowB R) := by
    unfold RawTable.findInsertSlot RawTable.fixup
    rw [hs, h1]
    simp [hf]
  have hle := (hst.rep.findInsertSlot_spec hin).1
  refine hA.walk hp wFixup ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hI' := hI.leaf he hA (mA := [(67, 16)]) rfl hm (edgeOk2_within ok_fixup) (g' := gOf σFixByte (fixup.envAt k g st.data))
    fun j hj ↦ gOf_lt (m := 38) (by decide) (by omega) _
  have e55 : gOf σFixByte (fixup.envAt k g st.data) 55 = BitVec.ofNat 64 (lowB R) := hc
  have e59 : gOf σFixByte (fixup.envAt k g st.data) 59 = ctrl + BitVec.ofNat 64 (lowB R) := by
    show BinOp.apply .add .W64 (g 38) ((Sym.un .ctz .W32 (specT (.load 7 0 8) (.load 7 8 8))).eval (fixup.envAt k g st.data)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hc, hT.1]
  obtain ⟨w1, w2, w3⟩ := ctrl_win hI'.st hI.mask0 (j := lowB R) (n := 1) (by omega) (by decide) (B := fixByte) (r := 7) (by decide)
  have hpc : st'.pc = Host.addrOf (k + fixByte.i) := hpc
  refine Goal.to (j' := 21) (step1 (B := fixByte) (P' := fact c cur 21) he rfl (by decide) rfl
    (al := [(.bin .add .W64 (.var 38) (.var 55), 7, 0)]) rfl hA hm hpc ok_fixup hI'.base.bg hI'.st.held.own (by decide) (e59 ▸ w1)
    (e59 ▸ w2) (e59 ▸ w3) (fun q hq ↦ ?_)
    ⟨s, hn, ctrl, t, hI', h49, hT, by rw [toNat_of_ofNat e55 (by omega)]; exact hin⟩) μ_fix.1
  obtain rfl := List.mem_singleton.mp hq
  rw [base7 (B := fixByte) (gh := 59) (n := 1) (tl := []) rfl, e59]
  show BinOp.apply .add .W64 (g 38) (gOf σFixByte (fixup.envAt k g st.data) 55) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e55, hT.1]
  exact (BitVec.add_zero _).symm

/-- **The fix-up's byte** (`21`). -/
theorem s_fixByte (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 21) (fact c cur 21) g st) : Goal rt k c cur 21 g st := by
  replace hA : c.x.At k cur fixByte (fact c cur 21) g st := hA
  obtain ⟨s, hn, ctrl, t, hI, h49, hT, hin⟩ := hA.at2.p
  have hst := hI.st
  have hle := (hst.rep.findInsertSlot_spec hin).1
  have h7 : (fixByte.envAt k g st.data).base 7 = ctrl + g 55 := by
    have h1 := alias_of hA (x := .bin .add .W64 (.var 38) (.var 55)) (o := 0) (by decide)
    have h2' : (Sym.bin .add .W64 (.var 38) (.var 55)).eval (fixByte.envAt k g st.data) = ctrl + g 55 := by
      show BinOp.apply .add .W64 (g 38) (g 55) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hT.1]
    exact (h2'.symm.trans (h1.trans (BitVec.add_zero _))).symm
  have e : g 55 = BitVec.ofNat 64 (g 55).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbt := (full_eval (E := fixByte.envAt k g st.data) (x := t.ctrl (g 55).toNat) (load_ctrl (by
    rw [h7]; exact (congrArg (fun x ↦ st.data.dmem.get? (ctrl + x)) e).trans (hst.tbl.ctrlBytes _ (by unfold HashTable.ctrlLen; omega))))).2
  refine hA.walk hp wFixByte ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hI' := hI.leaf he hA (mA := [(59, 1)]) rfl hm (edgeOk2_within ok_fixByte) (g' := gOf σFixStore (fixByte.envAt k g st.data))
    fun j hj ↦ gOf_lt (m := 38) (by decide) (by omega) _
  have hpc : st'.pc = Host.addrOf (k + store.i) := hpc
  refine Goal.to (j' := 22) (at_store he hA hm hpc ok_fixByte hI' h49 hT (I := (g 55).toNat) e hbt ?_ hin) μ_fix.2.1
  show BinOp.apply .add .W64 (g 38) (g 55) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hT.1, ← e]

end


end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
