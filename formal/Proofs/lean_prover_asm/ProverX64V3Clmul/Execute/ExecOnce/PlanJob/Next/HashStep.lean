module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.HintStep
public import ProverX64V3Clmul.Pool.Fixups.Mask

/-!
# `next` (x86-64): the name's hash

- `s_hashLoop` (`5`): two bytes. `s_hashOdd` (`6`): the last byte of an odd count. `s_hashed` (`7`): the hash, and the probe's first group.
- `grp_win`: a group of the table's control bytes, a cut's window.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Kraken.Labels] {c : NC} {cur : List Region} {g : Nat → BitVec 64} {E : Env}

/-- A byte of the name. -/
theorem name_byte (he : c.Entry) {m : MachineData} {s : String} (h : HName c cur g m s) {o : Nat} (ho : o < s.toUTF8.toList.length) :
    WordAt m.dmem (g 31 + BitVec.ofNat 64 o) 1 (s.toUTF8.toList[o]).toNat := by
  obtain ⟨hph, i, j, x, -, hn⟩ := h
  have hr := hn.inR o (by rwa [ProverAsm.Model.Shim.length_toUTF8_toList] at ho)
  refine wordAt_of_digits (n := 1) (UInt8.toNat_lt _) fun i hi ↦ ?_
  obtain rfl : i = 0 := by omega
  rw [BitVec.add_zero, hph.reads he _ (he.names _ hr), hn.bytes o ho, Nat.pow_zero, Nat.div_one, UInt8.ofNat_toNat]

theorem odd_eval {n : Nat} (h : E.vars 32 = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 32) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.vars 32) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, toNat_low, toNat_ext, BitVec.toNat_and, toNat_low, toNat_low]
  simp only [BitVec.toNat_ofNat, Width.bits]
  rw [show 1 % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod, Nat.mod_mod_of_dvd n (show 2 ^ 8 ∣ 2 ^ 64 by decide),
    Nat.mod_mod_of_dvd n (show 2 ∣ 2 ^ 8 by decide)]
  have h2 := Nat.mod_lt n (show 0 < 2 by decide)
  rw [Nat.mod_eq_of_lt (show n % 2 < 2 ^ 8 by omega)]
  exact Iff.rfl

omit [Kraken.Labels] in
theorem less_two {n : Nat} : BitVec.ofNat 64 18446744073709551614 + BitVec.ofNat 64 (n + 2) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-! ## The probe's first group -/

/-- The key's `h2` in each byte. -/
theorem bcast_eval {x : Sym} {n : Nat} (hx : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (bcastT (.bin .shr .W64 x (.lit 57))).eval E = rep8bv (BitVec.ofNat 8 (HashTable.h2 n).toNat) := by
  unfold bcastT
  rw [show ∀ u : Sym, rep8 (.un .trunc .W8 (.un .trunc .W32 u)) = rep8 (mkUn .trunc .W8 (.un .trunc .W32 u)) from fun _ ↦ rfl, eval_rep8]
  congr 1
  simp only [Sym.eval, hx, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  rw [ProverX64V3Clmul.Pool.Fixups.shiftCount_lit (show 57 < 64 by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_ext, toNat_low, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    HashTable.h2, UInt8.toNat_ofNat']
  simp only [Width.bits]
  omega

omit [Kraken.Labels] in
theorem and_mask_eq {X : BitVec 64} {m : Nat} (hm : m < 2 ^ 64) : X &&& BitVec.ofNat 64 m = BitVec.ofNat 64 (X.toNat &&& m) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hm)]

/-- A group's address. -/
theorem group_eval {a p m : Sym} {ctrl X : BitVec 64} {mask : Nat} (ha : a.eval E = ctrl) (hp : p.eval E = X)
    (hm : m.eval E = BitVec.ofNat 64 mask) (hlt : mask < 2 ^ 64) :
    (groupAt a p m).eval E = ctrl + BitVec.ofNat 64 (X.toNat &&& mask) := by
  simp only [groupAt, Sym.eval, ha, hp, hm, BinOp.apply, low_W64, ext_W64]
  rw [and_mask_eq hlt]

section
variable {d : DataMem} {hn : VecHdr} {vn : List (String × Nat)} {ctrl : BitVec 64} {t : RawTable String Nat} {tm : String → Option Nat}

/-- The table's block. -/
theorem St.blk (h : St c cur d hn vn ctrl t tm) (h0 : t.mask ≠ 0) : tblBlk ctrl t.mask ∈ cur ∧ BlkN ctrl t.mask ∧
    HashTable.block 24 ctrl t.mask = [tblBlk ctrl t.mask] := by
  have h3 := h.rep.small.resolve_left h0
  have hb := block_eq (ctrl := ctrl) h.rep.pow2 h3
  have hm : tblBlk ctrl t.mask ∈ cur := by
    rw [h.eq, hb]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact ⟨hm, blkN_of (h.held.own _ hm).2.1, hb⟩

theorem St.maskLt (h : St c cur d hn vn ctrl t tm) : t.mask < 2 ^ 64 := Nat.lt_of_lt_of_le (word_lt h.tbl.mask) (by decide)

/-- **A group of the table's control bytes** is in its block. -/
theorem grp_win (h : St c cur d hn vn ctrl t tm) (h0 : t.mask ≠ 0) {pos : Nat} (hpos : pos ≤ t.mask) {B : Cut2} {r : Nat}
    (hr : r ∈ B.born) : c.x.Win cur B r (ctrl + BitVec.ofNat 64 pos) 16 ∧ Mapped d (ctrl + BitVec.ofNat 64 pos) 16 ∧
      NoWrap (ctrl + BitVec.ofNat 64 pos) 16 := by
  obtain ⟨hm, hN, -⟩ := h.blk h0
  have hw := hN.ctrl_in (j := pos) (n := 16) (by omega) (by omega)
  exact ⟨win_blk hm hw hr, Within.mapped hw (h.held.own _ hm).1, Within.noWrap hw (h.held.own _ hm).2.1⟩

end

end

section
variable [Host] {c : NC} {k : Nat} {rt : Runtime} {cur : List Region} {g : Nat → BitVec 64} {st : MachineState} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop}

theorem HName.leaf {s : String} (h : HName c cur g st.data s) (hA : c.x.At k cur A P g st) {mA : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ mA) {S : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) S d')
    (hw : writesWithin S lim0 = true) {g' : Nat → BitVec 64} (hg : ∀ j < 33, g' j = g j) : HName c cur g' d' s := by
  obtain ⟨hph, i, j, x, hh, hn⟩ := h
  exact ⟨hph.leaf hA hrs hm hw (hph.base.bg.keep fun j hj ↦ hg j (by omega)), i, j, x, hh.keep fun j _ hj ↦ hg j (by omega),
    hn.keep (hg _ (by decide)) (hg _ (by decide))⟩

omit [Host] in
theorem HName.size [Kraken.Labels] {m : MachineData} {s : String} (h : HName c cur g m s) :
    s.utf8ByteSize < 2 ^ 64 ∧ g 32 = BitVec.ofNat 64 s.utf8ByteSize ∧ ReadsIn c.N (g 31) s.utf8ByteSize ∧ NoWrap (g 31) s.utf8ByteSize := by
  obtain ⟨-, i, j, x, -, hn⟩ := h
  exact ⟨hn.lt, hn.g32, hn.inR, hn.noWrap⟩

omit [Host] in
/-- Bytes of the name, as a window. -/
theorem name_win [Kraken.Labels] (he : c.Entry) {m : MachineData} {s : String} (h : HName c cur g m s) {o n : Nat}
    (ho : o + n ≤ s.utf8ByteSize) (hn : 0 < n) {B : Cut2} {r : Nat} (hro : r ∈ B.ro) (hbo : r ∉ B.born) :
    c.x.Win cur B r (g 31 + BitVec.ofNat 64 o) n ∧ Mapped m.dmem (g 31 + BitVec.ofNat 64 o) n ∧ NoWrap (g 31 + BitVec.ofNat 64 o) n := by
  obtain ⟨hlt, -, hr, hw⟩ := h.size
  have hr' : ReadsIn c.R (g 31 + BitVec.ofNat 64 o) n := fun l hl ↦ by
    rw [addr_add]
    exact he.names _ (hr _ (by omega))
  have hw' : NoWrap (g 31 + BitVec.ofNat 64 o) n := by
    unfold NoWrap at *
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨win_read he hr' hw' hn hro hbo, mapped_read he (h.1.reads he) hr', hw'⟩

/-- **Two bytes** (`5`). -/
theorem s_hashLoop (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 5) (fact c cur 5) g st) : Goal rt k c cur 5 g st := by
  replace hA : c.x.At k cur hashLoop (fact c cur 5) g st := hA
  obtain ⟨s, m, hn, hl⟩ := hA.at2.p
  obtain ⟨hlt, h32, -, -⟩ := hn.size
  have hlen : s.toUTF8.toList.length = s.utf8ByteSize := ProverAsm.Model.Shim.length_toUTF8_toList s
  have h2 := hl.lt
  have hev := hl.even
  have hb7 := base7 (B := hashLoop) (gh := 34) (n := 2) (tl := []) rfl g k st.data
  have hld : ∀ o, (h : o < 2) → (hashLoop.envAt k g st.data).load 7 o 1 =
      BitVec.ofNat 64 (s.toUTF8.toList[m + o]'(by rw [hlen]; omega)).toNat := fun o ho ↦ load_word (by
    rw [hb7, hl.g34, addr_add]
    exact name_byte he hn (by rw [hlen]; omega))
  have h33 : (step2T (.var 33) (.load 7 0 1) (.load 7 1 1)).eval (hashLoop.envAt k g st.data) = BitVec.ofNat 64 (hashAcc s (m + 2)) := by
    rw [step2_eval (E := hashLoop.envAt k g st.data) (h := .var 33) (b0 := .load 7 0 1) (b1 := .load 7 1 1) (H := hashAcc s m) hl.g33 (hashAcc_lt s m) (hld 0 (by decide)) (UInt8.toNat_lt _) (hld 1 (by decide)) (UInt8.toNat_lt _),
      hashAcc_succ (k := m + 1) (by rw [hlen]; omega), hashAcc_succ (k := m) (by rw [hlen]; omega)]
    rfl
  have h35 : (Sym.bin .add .W64 (.lit 18446744073709551614) (.var 35)).eval (hashLoop.envAt k g st.data) =
      BitVec.ofNat 64 (s.utf8ByteSize / 2 * 2 - (m + 2)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (g 35) = _
    rw [hl.g35, show s.utf8ByteSize / 2 * 2 - m = (s.utf8ByteSize / 2 * 2 - (m + 2)) + 2 by omega]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact less_two
  have hc35 : ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551614) (.var 35)) (.lit 0)).not).eval
      (hashLoop.envAt k g st.data) = !decide (s.utf8ByteSize / 2 * 2 = m + 2) := by
    rw [eval_not, eval_cmpEq, h35]
    congr 1
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.sub_self]; rfl⟩
    have := congrArg BitVec.toNat h
    rw [toNat_of_ofNat rfl (by omega)] at this
    have : s.utf8ByteSize / 2 * 2 - (m + 2) = 0 := this
    omega
  have hodd := odd_eval (E := hashLoop.envAt k g st.data) h32
  refine hA.walk hp wHashLoop ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := hc35.symm.trans hc.1
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hne
    have hn' := hn.leaf hA (mA := [(34, 2)]) rfl hm (edgeOk2_within ok_hashLoop.1)
      (g' := gOf σLoopStep (hashLoop.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 33) (by decide) hj _
    have e34 : gOf σLoopStep (hashLoop.envAt k g st.data) 34 = gOf σLoopStep (hashLoop.envAt k g st.data) 31 + BitVec.ofNat 64 (m + 2) := by
      show (hashLoop.envAt k g st.data).base 7 + BitVec.ofInt 64 2 = g 31 + _
      rw [hb7, hl.g34, ← addr_add]
      rfl
    obtain ⟨w1, w2, w3⟩ := name_win he hn' (o := m + 2) (n := 2) (by omega) (by decide) (B := hashLoop) (r := 7) (by decide) (by decide)
    have hpc : st'.pc = Host.addrOf (k + hashLoop.i) := hpc
    refine Goal.to (j' := 5) (step1 (B := hashLoop) (P' := fact c cur 5) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_hashLoop.1
      hn'.1.base.bg hn'.1.held.own (by decide) (e34 ▸ w1) (e34 ▸ w2) (e34 ▸ w3) (fun q hq ↦ by cases hq)
      ⟨s, m + 2, hn', by omega, by omega, h33, e34, h35⟩) (μ_loop ?_)
    rw [show gOf σLoopStep (hashLoop.envAt k g st.data) 35 = _ from h35, hl.g35, toNat_of_ofNat rfl (by omega),
      toNat_of_ofNat rfl (by omega)]
    omega
  · have hz := hc35.symm.trans hc.2.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at hz
    have ho := hodd.symm.trans hc.1
    rw [decide_eq_true_eq] at ho
    have hn' := hn.leaf hA (mA := [(34, 2)]) rfl hm (edgeOk2_within ok_hashLoop.2.1)
      (g' := gOf σLoopDone (hashLoop.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 33) (by decide) hj _
    have hpc : st'.pc = Host.addrOf (k + hashed.i) := hpc
    refine Goal.to (j' := 7) (step0 (B := hashed) (P' := fact c cur 7) he rfl (by decide) rfl rfl hA hm hpc ok_hashLoop.2.1
      hn'.1.base.bg hn'.1.held.own ⟨s, hn', ?_⟩) μ_done
    show (Sym.bin .xor .W64 (step2T (.var 33) (.load 7 0 1) (.load 7 1 1)) (.lit 255)).eval (hashLoop.envAt k g st.data) = _
    rw [xor_eval h33 (n := 255) rfl, show m + 2 = s.utf8ByteSize by omega]
  · have hz := hc35.symm.trans hc.2.1
    rw [Bool.not_eq_false', decide_eq_true_eq] at hz
    have ho := hodd.symm.trans hc.1
    rw [decide_eq_false_iff_not] at ho
    have hn' := hn.leaf hA (mA := [(34, 2)]) rfl hm (edgeOk2_within ok_hashLoop.2.2)
      (g' := gOf σLoopOdd (hashLoop.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 33) (by decide) hj _
    have em : m + 2 = s.utf8ByteSize - 1 := by omega
    have e34 : gOf σLoopOdd (hashLoop.envAt k g st.data) 34 =
        gOf σLoopOdd (hashLoop.envAt k g st.data) 31 + BitVec.ofNat 64 (s.utf8ByteSize - 1) := by
      show (hashLoop.envAt k g st.data).base 7 + BitVec.ofInt 64 2 = g 31 + _
      rw [hb7, hl.g34, ← em, ← addr_add]
      rfl
    obtain ⟨w1, w2, w3⟩ := name_win he hn' (o := s.utf8ByteSize - 1) (n := 1) (by omega) (by decide) (B := hashOdd) (r := 7) (by decide)
      (by decide)
    have hpc : st'.pc = Host.addrOf (k + hashOdd.i) := hpc
    exact Goal.to (j' := 6) (step1 (B := hashOdd) (P' := fact c cur 6) he rfl (by decide) rfl (al := []) rfl hA hm hpc ok_hashLoop.2.2
      hn'.1.base.bg hn'.1.held.own (by decide) (e34 ▸ w1) (e34 ▸ w2) (e34 ▸ w3) (fun q hq ↦ by cases hq)
      ⟨s, hn', by omega, em ▸ h33, e34⟩) μ_odd

/-- **The last byte** (`6`). -/
theorem s_hashOdd (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 6) (fact c cur 6) g st) : Goal rt k c cur 6 g st := by
  replace hA : c.x.At k cur hashOdd (fact c cur 6) g st := hA
  obtain ⟨s, hn, hl⟩ := hA.at2.p
  have hlen : s.toUTF8.toList.length = s.utf8ByteSize := ProverAsm.Model.Shim.length_toUTF8_toList s
  have ho := hl.odd
  have hb7 := base7 (B := hashOdd) (gh := 34) (n := 1) (tl := []) rfl g k st.data
  have hld : (hashOdd.envAt k g st.data).load 7 0 1 = BitVec.ofNat 64 (s.toUTF8.toList[s.utf8ByteSize - 1]'(by rw [hlen]; omega)).toNat := load_word (by
    rw [hb7, hl.g34, BitVec.add_zero]
    exact name_byte he hn (by rw [hlen]; omega))
  refine hA.walk hp wHashOdd ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hn' := hn.leaf hA (mA := [(34, 1)]) rfl hm (edgeOk2_within ok_hashOdd)
    (g' := gOf σOddDone (hashOdd.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 33) (by decide) hj _
  have hpc : st'.pc = Host.addrOf (k + hashed.i) := hpc
  refine Goal.to (j' := 7) (step0 (B := hashed) (P' := fact c cur 7) he rfl (by decide) rfl rfl hA hm hpc ok_hashOdd
    hn'.1.base.bg hn'.1.held.own ⟨s, hn', ?_⟩) μ_last
  show (Sym.bin .xor .W64 (stepT (.var 33) (.load 7 0 1)) (.lit 255)).eval (hashOdd.envAt k g st.data) = _
  rw [xor_eval (step_eval (E := hashOdd.envAt k g st.data) (h := .var 33) (b := .load 7 0 1) (H := hashAcc s (s.utf8ByteSize - 1)) hl.g33 (hashAcc_lt _ _) hld (UInt8.toNat_lt _)) (n := 255) rfl,
    ← hashAcc_succ (by rw [hlen]; omega), show s.utf8ByteSize - 1 + 1 = s.utf8ByteSize by omega]

/-- **The hash** (`7`), and the probe's first group. -/
theorem s_hashed (he : c.Entry) (hp : Placed code k) (hA : c.x.At k cur (node 7) (fact c cur 7) g st) : Goal rt k c cur 7 g st := by
  replace hA : c.x.At k cur hashed (fact c cur 7) g st := hA
  obtain ⟨s, hn, hl⟩ := hA.at2.p
  have hst := hn.1.st he
  have hmask := hst.maskLt
  have b4 := Env.base_eq (base_at (B := hashed) (more := []) rfl hn.1.base.bg k st.data (r := 4) (by decide) rfl)
  have l0 : (hashed.envAt k g st.data).load 4 0 8 = c.h.ctrl := load_wordAt' (by rw [b4, BitVec.add_zero]; exact hst.tbl.ptr)
  have l8 : (hashed.envAt k g st.data).load 4 8 8 = BitVec.ofNat 64 c.h.t.mask := load_word (by rw [b4]; exact hst.tbl.mask)
  have hH : hashT.eval (hashed.envAt k g st.data) = BitVec.ofNat 64 (strFoldHash s) := hash_eval (x := .var 33) hl
  have hHlt : strFoldHash s < 2 ^ 64 := foldStep_lt _ _
  have h60 : (groupAt (.load 4 0 8) hashT (.load 4 8 8)).eval (hashed.envAt k g st.data) =
      c.h.ctrl + BitVec.ofNat 64 (strFoldHash s &&& c.h.t.mask) := by
    rw [group_eval (E := hashed.envAt k g st.data) (a := .load 4 0 8) (m := .load 4 8 8) l0 hH l8 hmask, toNat_of_ofNat rfl hHlt]
  refine hA.walk hp wHashed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hn' := hn.leaf hA (mA := []) rfl hm (edgeOk2_within ok_hashed.1)
    (g' := gOf σProbe (hashed.envAt k g st.data)) fun j hj ↦ gOf_lt (m := 36) (by decide) (by omega) _
  have hst' := hn'.1.st he
  have hP : ProbeP c (gOf σProbe (hashed.envAt k g st.data)) s 0 :=
    ⟨hH, l0, l8, by
      show (hashT.eval (hashed.envAt k g st.data)).toNat &&& _ = _
      rw [hH, toNat_of_ofNat rfl hHlt]; rfl, rfl, bcast_eval hH hHlt, Nat.succ_pos _, fun n' h ↦ absurd h (Nat.not_lt_zero _),
      fun n' h ↦ absurd h (Nat.not_lt_zero _)⟩
  have e60 : gOf σProbe (hashed.envAt k g st.data) 60 = _ := h60
  by_cases h0 : c.h.t.mask = 0
  · obtain ⟨hw, hr⟩ := he.empty h0
    have e60 : gOf σProbe (hashed.envAt k g st.data) 60 = c.h.ctrl := by rw [e60, h0, Nat.and_zero]; exact BitVec.add_zero _
    have hr' : ReadsIn c.R c.h.ctrl 16 := fun o ho ↦ hr _ (inRange_base_add ho)
    have hpc : st'.pc = Host.addrOf (k + group0.i) := hpc
    refine Goal.to (j' := 9) (step1 (B := group0) (P' := fact c cur 9) he rfl (by decide) rfl (al := [(groupS, 7, 0)]) rfl hA hm hpc
      ok_hashed.2 hn'.1.base.bg hn'.1.held.own (by decide) (e60 ▸ win_read he hr' hw (by decide) (by decide) (by decide))
      (e60 ▸ mapped_read he (hn'.1.reads he) hr') (e60 ▸ hw) (fun q hq ↦ ?_) ⟨s, 0, hn', hP, h0⟩) μ_probe.2
    obtain rfl := List.mem_singleton.mp hq
    rw [base7 (B := group0) (gh := 60) (n := 16) (tl := []) rfl]
    exact (BitVec.add_zero _).symm
  · obtain ⟨w1, w2, w3⟩ := grp_win hst' h0 (pos := strFoldHash s &&& c.h.t.mask) Nat.and_le_right (B := group) (r := 7) (by decide)
    have hpc : st'.pc = Host.addrOf (k + group.i) := hpc
    refine Goal.to (j' := 8) (step1 (B := group) (P' := fact c cur 8) he rfl (by decide) rfl (al := [(groupS, 7, 0)]) rfl hA hm hpc
      ok_hashed.1 hn'.1.base.bg hn'.1.held.own (by decide) (e60 ▸ w1) (e60 ▸ w2) (e60 ▸ w3) (fun q hq ↦ ?_)
      ⟨s, 0, hn', hP, h0⟩) μ_probe.1
    obtain rfl := List.mem_singleton.mp hq
    rw [base7 (B := group) (gh := 60) (n := 16) (tl := []) rfl]
    exact (BitVec.add_zero _).symm

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
