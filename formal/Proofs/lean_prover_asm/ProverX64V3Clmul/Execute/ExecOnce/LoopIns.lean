module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopTabI
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name's insert into the map (744 to 586)

- `h2_byte`, `bkt_alg`, `grow_eval`: the byte stored, the bucket's address, `growth_left`;
- `InsM`: the memory between the slot's byte and the rest;
- `c744_step`: the slot's byte written;
- `c745_step`: the mirror, the bucket and the header, to the name's id written (586), the index's panic dead.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **The memory with the slot's control byte `b` written**: elsewhere a memory of the buffers. -/
def InsM (c : Call) (bl0 : List Region) (M0 : DataMem → Prop) (h : StrHdr) (ss : List StrE) (ps : List Nat) (i : Nat)
    (b : UInt8) (d : DataMem) : Prop :=
  ∃ d0, StrM c M0 h ss ps d0 ∧ d.get? (h.ctrl + BitVec.ofNat 64 i) = some b ∧
    ∀ a, Held c (h.blocks ++ bl0) a → a ≠ h.ctrl + BitVec.ofNat 64 i → d.get? a = d0.get? a

/-- **At 745**: the insert's ghosts, the mirror's byte (region 12, ghost 159) and the bucket (region 13, 160). -/
structure InsG2 (h : StrHdr) (s : String) (n i : Nat) (g : Nat → BitVec 64) : Prop where
  ins : InsG h s n i g
  mirW : g 159 = h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i)
  bktW : g 160 = HashTable.bucketAt h.ctrl 24 i

/-- The ghosts at the name's start with the new buffers' words. -/
def mixG (g1 g : Nat → BitVec 64) : Nat → BitVec 64 := fun j ↦ if 56 ≤ j ∧ j ≤ 65 then g j else g1 j

/-- The bucket's end. -/
abbrev bktEnd : Sym := .bin .add .W64 (.var 62) (.bin .mul .W64 (negR (.var 148)) (.lit 8))

end

public section

theorem inRange_one {a b : BitVec 64} (h : InRange b 1 a) : a = b := by
  obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr h
  obtain rfl : j = 0 := by omega
  exact BitVec.add_zero _

theorem bkt_alg (ctrl : BitVec 64) (I : Nat) :
    ctrl + (-BitVec.ofNat 64 I + -BitVec.ofNat 64 I * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 - BitVec.ofNat 64 24 =
      HashTable.bucketAt ctrl 24 I := by
  unfold HashTable.bucketAt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {E : Env}

/-- **The byte an insert stores** is the hash's `h2`. -/
theorem h2_byte {H : Nat} (hH : H < 2 ^ 64) (h99 : E.vars 99 = BitVec.ofNat 64 H) :
    Sym.byteOf ((Sym.un .trunc .W8 h2S).eval E) 0 = HashTable.h2 H := by
  have hs : (h2S.eval E).toNat = H / 2 ^ 57 := by
    show (BinOp.apply .shr .W64 (E.vars 99) (BitVec.ofNat 64 57)).toNat = _
    rw [h99]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl]
    refine (BitVec.toNat_ushiftRight (BitVec.ofNat 64 H) 57).trans ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hH, Nat.shiftRight_eq_div_pow]
  have ht : ((Sym.un .trunc .W8 h2S).eval E).toNat = H / 2 ^ 57 % 256 := by
    show (UnOp.apply .trunc .W8 (h2S.eval E)).toNat = _
    simp only [UnOp.apply, toNat_ext, toNat_low, Width.bits]
    rw [hs]
  apply UInt8.toNat_inj.mp
  unfold HashTable.h2
  rw [Sym.byteOf, ht, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  generalize H / 2 ^ 57 = y
  omega

/-- `growth_left`: one less for an `EMPTY` slot. -/
theorem grow_eval {G : Nat} (h64 : E.vars 64 = BitVec.ofNat 64 G) (hG : 0 < G)
    (h154 : E.vars 154 = BitVec.ofNat 64 255) : grS.eval E = BitVec.ofNat 64 (G - 1) := by
  have h1 : (Sym.un (.zext .W8) .W32 (.bin .merge .W8 (.var 154) (.bin .and .W8 (.var 154) (.lit 1)))).eval E =
      BitVec.ofNat 64 1 := by
    simp only [Sym.eval, h154]
    decide
  show BinOp.apply .sub .W64 (E.vars 64) (Sym.eval E _) = _
  rw [h64, h1]
  simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨m, rfl⟩ : ∃ m, G = m + 1 := ⟨G - 1, by omega⟩
  rw [BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_sub_cancel]

/-- The index's bound holds: the panic is dead. -/
theorem idx_ok {n : Nat} (h61 : E.vars 61 = BitVec.ofNat 64 (n + 1)) (h155 : E.vars 155 = BitVec.ofNat 64 n)
    (h32 : n + 1 < 2 ^ 32) :
    (SBool.and (.not (.cmp .ult .W64 (.var 61) (.un .trunc .W32 (.var 155))))
      (.not (.cmp .eq .W64 (.var 61) (.un .trunc .W32 (.var 155))))).eval E = true := by
  have ht : ((Sym.un .trunc .W32 (.var 155)).eval E).toNat = n := by
    show (UnOp.apply .trunc .W32 (E.vars 155)).toNat = n
    rw [h155]
    exact trunc32_toNat (by omega)
  have h1 : (E.vars 61).toNat = n + 1 := by
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (!((low .W64 (E.vars 61)).ult (low .W64 ((Sym.un .trunc .W32 (.var 155)).eval E))) &&
    !(low .W64 (E.vars 61) == low .W64 ((Sym.un .trunc .W32 (.var 155)).eval E))) = true
  rw [low_W64, low_W64, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · unfold BitVec.ult
    exact decide_eq_false (by omega)
  · rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    omega

end

variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64}
  {st : MachineState} {e p : BitVec 64} {s : String} {v n i : Nat}

/-- The mirror's byte and the bucket, apart. -/
theorem mir_bkt {σ' : RtState} {d : MachineData} (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d) {nS nP : Nat}
    (hO : MidOk c bl0 M0 h nS nP tm) (hi : i ≤ h.t.mask) :
    Apart (h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i)) 1 (HashTable.bucketAt h.ctrl 24 i) 24 ∧
      NoWrap (HashTable.bucketAt h.ctrl 24 i) 24 ∧ Mapped d.dmem (HashTable.bucketAt h.ctrl 24 i) 24 ∧
      (∀ q < 24, c.fr.Heapish (HashTable.bucketAt h.ctrl 24 i + BitVec.ofNat 64 q)) ∧
      HashTable.bucketAt h.ctrl 24 i = h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)) +
        BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1) - 24 * (i + 1)) := by
  have hY := mem_t (bl0 := bl0) hO.tblk
  have hnw : NoWrap _ _ := (hrt.handed _ hY).2.1
  have hC : 24 * (h.t.mask + 1) ≤ HashTable.ctrlOff 24 (h.t.mask + 1) := by
    unfold HashTable.ctrlOff
    omega
  have hml := mirror_lt h.t.mask i
  have hb := bktI_addr h.ctrl (C := HashTable.ctrlOff 24 (h.t.mask + 1)) (i := i) (by omega)
  obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt hY (o := HashTable.ctrlOff 24 (h.t.mask + 1) - 24 * (i + 1)) (n := 24)
    (by show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16; omega) (by decide)
  simp only [← hb] at w1 w2 w3
  refine ⟨?_, w1, w2, w3, hb⟩
  rw [hb, ← ctrl_addr h.ctrl (HashTable.ctrlOff 24 (h.t.mask + 1))]
  generalize h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)) = x at hnw
  generalize HashTable.ctrlOff 24 (h.t.mask + 1) = C at hnw hC
  have hnw' : x.toNat + (C + h.t.mask + 1 + 16) ≤ 2 ^ 64 := hnw
  have e1 : (x + BitVec.ofNat 64 (C + mirrorPos h.t.mask i)).toNat = x.toNat + (C + mirrorPos h.t.mask i) :=
    toNat_add_ofNat _ _ (by omega)
  have e2 : (x + BitVec.ofNat 64 (C - 24 * (i + 1))).toNat = x.toNat + (C - 24 * (i + 1)) :=
    toNat_add_ofNat _ _ (by omega)
  unfold Apart
  rw [e1, e2]
  omega

/-- **744's step**: the slot's control byte. -/
theorem c744_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hG : InsG h s n i g) (hA : AtMid k c D c744 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', InsG2 h s n i g' ∧ NewG g1 e p s v g' ∧
      MidG h ss.length ps.length g' ∧
      AtD k c D c745 (PAft c g0 (h.blocks ++ bl0) (InsM c bl0 M0 h ss ps i (HashTable.h2 (strFoldHash s)))) g' st')
      st := by
  have hP := hA.at'.p
  obtain ⟨σ1, hrt⟩ := hP.rt
  have hle := hG.le
  have hr12 : (c744.envAt k g st.data).regions[12]? = some (g 158, 1) := rfl
  have hwl : WinIn (c744.envAt k g st.data) (h.blocks ++ bl0) [(12, 0, 1)] := fun q hq b sz hb ↦ by
    obtain rfl := List.mem_singleton.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hb))
    refine ⟨Nat.le_refl _, _, mem_t hO.tblk, HashTable.ctrlOff 24 (h.t.mask + 1) + i, ?_, ?_⟩
    · exact hG.win.trans (ctrl_addr _ _ _).symm
    · show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16
      omega
  have hk : ∀ j, j < 159 → gOf σMi (c744.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 159) (by decide) hj
  have h159 : gOf σMi (c744.envAt k g st.data) 159 = h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 62) (g 152)) (BitVec.ofNat 64 16) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, hG.mir, hA.mid.g62]
  have h160 : gOf σMi (c744.envAt k g st.data) 160 = HashTable.bucketAt h.ctrl 24 i := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 62) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (UnOp.apply .neg .W64 (g 148)) (BinOp.apply .mul .W64 (UnOp.apply .neg .W64 (g 148)) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 24) = _
    rw [hG.slot, hA.mid.g62]
    simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64]
    exact bkt_alg _ _
  refine At2.walk hp hA.at' wk744 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    ⟨⟨hle, hG.nf, (hk 148 (by decide)).trans hG.slot, by rw [hk 152 (by decide)]; exact hG.mir,
      (hk 154 (by decide)).trans hG.old, (hk 155 (by decide)).trans hG.id, (hk 158 (by decide)).trans hG.win, hG.ins⟩,
      h159, h160⟩,
    hA.new.of fun j hj _ ↦ hk j (by omega), hA.mid.of fun j _ hj ↦ hk j (by omega), ?_⟩, trivial⟩
  refine edge_W he (A := c744) (B := c745) (mA := [(158, 1)]) (mB := [(159, 1), (160, 24)]) rfl rfl rfl rfl rfl rfl
    (σ := σMi) (by decide) ok_c744 hA.at' hP hm hpc hwl (fun hkeep ↦ ⟨st.data.dmem, hP.mem, ?_, fun a ha hne ↦
      hkeep a ha fun hl ↦ hne ?_⟩) (fun σ' hrt ↦ ?_) fun q hq ↦ ?_
  · have h1 := write_var_byte hm hr12 (o := 0) (n := 1) (by decide)
      (fun j hj ↦ by obtain rfl : j = 0 := by omega
                     exact ent_memF.1) (j := 0) (by decide)
    rw [show BitVec.ofNat 64 (0 + 0) = 0#64 from rfl, BitVec.add_zero, hG.win] at h1
    exact h1.trans (congrArg some (h2_byte (E := c744.envAt k g st.data) (strFoldHash_lt s) hA.new.hash))
  · have hnw : NoWrap (g 158) 1 := by
      rw [hG.win]
      exact (ctl_win hrt hO (q := i) (n := 1) (by omega) (by decide)).1
    exact (inRange_one (lim_range hr12 hnw hl)).trans hG.win
  · obtain ⟨hap, b1, b2, b3, -⟩ := mir_bkt hrt hO hle
    have hml := mirror_lt h.t.mask i
    exact fresh_twoW he hl (A := c744) (mA := [(158, 1)]) rfl rfl hA.at' (w1 := 159) (n1 := 1) (w2 := 160) (n2 := 24)
      rfl rfl (rs2_gOf (by decide)) (by decide) (by decide) (by rw [h159, h160]; exact hap)
      (by rw [h159]; exact ctl_win hrt hO (by omega) (by decide)) (by rw [h160]; exact ⟨b1, b2, b3⟩)
  · simp only [c745, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hx : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) := fun x ↦ by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
    have h1 : BinOp.apply .add .W64 (g 62) (g 152) = gOf σMi (c744.envAt k g st.data) 159 + BitVec.ofInt 64 (-16) := by
      show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 62) (g 152)) (BitVec.ofNat 64 16) + _
      generalize BinOp.apply .add .W64 (g 62) (g 152) = y
      simp only [BinOp.apply, low_W64, ext_W64]
      exact hx y
    rcases hq with rfl | rfl | rfl
    · exact h1
    · exact (add64_comm _ _).trans h1
    · show bktEnd.eval (c744.envAt k g st.data) =
        BinOp.apply .sub .W64 (bktEnd.eval (c744.envAt k g st.data)) (BitVec.ofNat 64 24) + BitVec.ofNat 64 24
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.sub_add_cancel _ _).symm

/-- **745's step**: the entry in the map; to 586, the new stream's pops and the part's next id to be written. -/
theorem c745_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hn : ss.length = n + 1) (hnp : ps.length = n + 1) {X : Region} {o : Nat} (H : NmH c bl0 M0 X o e p s)
    {Xi : Region} (hXi : Xi ∈ bl0) {j : Nat} (h72 : g1 72 = Xi.1) (h74 : g1 74 = BitVec.ofNat 64 j)
    (hj : 4 * j + 4 ≤ Xi.2) (hG : InsG2 h s n i g) (hN : NewG g1 e p s v g) (hD : MidG h ss.length ps.length g)
    (hA : AtD k c D c745
      (PAft c g0 (h.blocks ++ bl0) (InsM c bl0 M0 h ss ps i (HashTable.h2 (strFoldHash s)))) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', StrG (h.ins i s p n) ss.length (mixG g1 g') ∧
      PutG (mixG g1 g') e v n j (h.p.ptr, 8 * h.p.cap.toNat) Xi g' ∧
      AtD k c D c586 (PAft c g0 ((h.ins i s p n).blocks ++ bl0) (StrM c M0 (h.ins i s p n) ss ps)) g' st') st := by
  have hP := hA.p
  obtain ⟨σ1, hrt⟩ := hP.rt
  obtain ⟨d0, hM, hb1, hd0⟩ := hP.mem
  obtain ⟨-, m1, mk, ml, mv⟩ := ent_memF
  have hle := hG.ins.le
  have h32 : n + 1 < 2 ^ 32 := hn ▸ hO.s32
  have hroom := hO.room
  have hpLe := hO.pLe
  have hml := mirror_lt h.t.mask i
  have hC : 24 * (h.t.mask + 1) ≤ HashTable.ctrlOff 24 (h.t.mask + 1) := by
    unfold HashTable.ctrlOff
    omega
  obtain ⟨hap, hbn, -, -, hba⟩ := mir_bkt hrt hO hle
  have hr12 : (c745.envAt k g st.data).regions[12]? = some (g 159, 1) := rfl
  have hr13 : (c745.envAt k g st.data).regions[13]? = some (g 160, 24) := rfl
  have hwl : WinIn (c745.envAt k g st.data) (h.blocks ++ bl0) [(12, 0, 1), (13, 0, 24)] := fun q hq b sz hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hb))
      refine ⟨Nat.le_refl _, _, mem_t hO.tblk, HashTable.ctrlOff 24 (h.t.mask + 1) + mirrorPos h.t.mask i, ?_, ?_⟩
      · exact hG.mirW.trans (ctrl_addr _ _ _).symm
      · show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16
        omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr13.symm.trans hb))
      refine ⟨Nat.le_refl _, _, mem_t hO.tblk, HashTable.ctrlOff 24 (h.t.mask + 1) - 24 * (i + 1), ?_, ?_⟩
      · exact hG.bktW.trans hba
      · show _ ≤ HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16
        omega
  -- the memory after the leaf
  have mem : ∀ {st1 : MachineState}, Match (c745.envAt k g st.data) wk745.S0 st1.data →
      (∀ a, Held c (h.blocks ++ bl0) a → ¬ InLim (c745.envAt k g st.data) [(12, 0, 1), (13, 0, 24)] a →
        st1.data.dmem.get? a = st.data.dmem.get? a) → StrM c M0 (h.ins i s p n) ss ps st1.data.dmem :=
    fun {st1} hm hkeep ↦ by
      have w1 := write_var_byte hm hr12 (o := 0) (n := 1) (by decide)
        (fun j hj ↦ by obtain rfl : j = 0 := by omega
                       exact m1) (j := 0) (by decide)
      rw [show BitVec.ofNat 64 (0 + 0) = 0#64 from rfl, BitVec.add_zero, hG.mirW] at w1
      have w1' := w1.trans (congrArg some (h2_byte (E := c745.envAt k g st.data) (strFoldHash_lt s) hN.hash))
      have wk := write_word hm hr13 (o := 0) (n := 8) (by decide) mk (BitVec.isLt _)
      have wl := write_word hm hr13 (o := 8) (n := 8) (by decide) ml (BitVec.isLt _)
      have ht : ((Sym.un .trunc .W32 (.var 155)).eval (c745.envAt k g st.data)).toNat = n := by
        show (UnOp.apply .trunc .W32 (g 155)).toNat = n
        rw [hG.ins.id]
        exact trunc32_toNat (by omega)
      have wv := write_word hm hr13 (o := 16) (n := 4) (by decide) mv (by rw [ht]; omega)
      rw [BitVec.add_zero, hG.bktW, show (Sym.var 96).eval (c745.envAt k g st.data) = p from hN.ptr] at wk
      rw [hG.bktW, show (Sym.var 94).eval (c745.envAt k g st.data) = _ from hN.len, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans H.lt (by decide))] at wl
      rw [hG.bktW, ht] at wv
      have offL : ∀ a, a ≠ h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i) →
          ¬ InRange (HashTable.bucketAt h.ctrl 24 i) 24 a →
          ¬ InLim (c745.envAt k g st.data) [(12, 0, 1), (13, 0, 24)] a := fun a n1 n2 hin ↦ by
        rcases inLim_append (l1 := [(12, 0, 1)]).mp hin with hin | hin
        · have hnw : NoWrap (g 159) 1 := by
            rw [hG.mirW]
            exact (ctl_win hrt hO (n := 1) (by omega) (by decide)).1
          exact n1 ((inRange_one (lim_range hr12 hnw hin)).trans hG.mirW)
        · have := lim_range hr13 (by rw [hG.bktW]; exact hbn) hin
          rw [hG.bktW] at this
          exact n2 this
      have hi1 : st1.data.dmem.get? (h.ctrl + BitVec.ofNat 64 i) = some (HashTable.h2 (strFoldHash s)) := by
        by_cases hmi : mirrorPos h.t.mask i = i
        · rw [hmi] at w1'
          exact w1'
        · have hY := mem_t (bl0 := bl0) hO.tblk
          have hnw : NoWrap _ _ := (hrt.handed _ hY).2.1
          have hnw' : (h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1))).toNat +
            (HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16) ≤ 2 ^ 64 := hnw
          refine (hkeep _ (.inl ⟨_, hY, ?_⟩) (offL _ (off_ne (by omega) (by omega) (Ne.symm hmi)) ?_)).trans hb1
          · rw [← ctrl_addr h.ctrl (HashTable.ctrlOff 24 (h.t.mask + 1))]
            exact ProverX64V3Clmul.Hints.inRange_off0
              (by show _ < HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16; omega)
          · rw [hba, ← ctrl_addr h.ctrl (HashTable.ctrlOff 24 (h.t.mask + 1))]
            exact slot_off hnw (by dsimp only; omega) (by dsimp only; omega) (.inr (by omega))
      exact ins_write he hO hrt hM hle (fun a ha n1 n2 n3 ↦ (hkeep a ha (offL a n2 n3)).trans (hd0 a ha n1)) hi1 w1'
        (fun hM0 ↦ ⟨wk, wl, (H.ref _ hM0).2.2⟩) wv
  -- the ghosts
  have hk : ∀ q, q < 130 → q ≠ 64 → q ≠ 65 → gOf σPt (c745.envAt k g st.data) q = g q := fun q h1 h2 h3 ↦
    gOf_off (List.lookup_eq_none_iff.mpr fun x hx ↦ by
      simp only [σPt, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [bne_iff_ne, ne_eq]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
  have ht : (Sym.un .trunc .W32 (.var 155)).eval (c745.envAt k g st.data) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply .trunc .W32 (g 155)).toNat = _
    rw [hG.ins.id, trunc32_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h130 : gOf σPt (c745.envAt k g st.data) 130 = BitVec.ofNat 64 n := (gOf_at rfl).trans ht
  have h162 : gOf σPt (c745.envAt k g st.data) 162 = BitVec.ofNat 64 n := (gOf_at (x := .var 155) rfl).trans hG.ins.id
  have g72 : g 72 = Xi.1 := (hN.keep 72 (by decide) (.inr (by decide))).trans h72
  have g74 : g 74 = BitVec.ofNat 64 j := (hN.keep 74 (by decide) (.inr (by decide))).trans h74
  have h131 : gOf σPt (c745.envAt k g st.data) 131 = h.p.ptr + BitVec.ofNat 64 (8 * n) := by
    show BinOp.apply .add .W64 (g 60) (BinOp.apply .mul .W64
      ((Sym.un .trunc .W32 (.var 155)).eval (c745.envAt k g st.data)) (BitVec.ofNat 64 8)) = _
    rw [ht, hD.g60]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [mul_ofNat]
  have h132 : gOf σPt (c745.envAt k g st.data) 132 = Xi.1 + BitVec.ofNat 64 (4 * j) := by
    show BinOp.apply .add .W64 (g 72) (BinOp.apply .mul .W64 (g 74) (BitVec.ofNat 64 4)) = _
    rw [g72, g74]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [mul_ofNat]
  have h64 : gOf σPt (c745.envAt k g st.data) 64 = BitVec.ofNat 64 (h.ins i s p n).t.growth := by
    refine (gOf_at (x := grS) rfl).trans
      ((grow_eval (E := c745.envAt k g st.data) hD.g64 hroom hG.ins.old).trans (congrArg _ ?_))
    show _ = if h.t.ctrl i = ctrlEmpty then h.t.growth - 1 else h.t.growth
    rw [ite_eq_left (noDel_empty hO.rep hO.noDel hle hG.ins.nf)]
  have h65 : gOf σPt (c745.envAt k g st.data) 65 = BitVec.ofNat 64 (h.ins i s p n).t.items := by
    show BinOp.apply .sub .W64 (g 65) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (h.t.items + 1)
    rw [hD.g65, BitVec.ofNat_add]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.sub_eq_add_neg]
    rfl
  have hidx := idx_ok (E := c745.envAt k g st.data) (hD.g61.trans (by rw [hnp])) hG.ins.id h32
  obtain ⟨hXp, hple⟩ := pop_slot (h := h) (np := n) (by omega)
  refine At2.walk hp hA wk745 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ absurd (hidx.symm.trans hc.1) (by decide), trivial⟩
  have hB := edge_W he (A := c745) (B := c586) (mA := [(159, 1), (160, 24)]) (mB := [(131, 8), (132, 4)]) rfl rfl
    rfl rfl rfl rfl (σ := σPt) (by decide) ok_c745 hA hP hm hpc hwl (M' := StrM c M0 (h.ins i s p n) ss ps)
    (fun hkeep ↦ mem hm hkeep)
    (fun σ' hrt ↦ by
      have hX := mem_p (bl0 := bl0) hXp
      have hI : Xi ∈ h.blocks ++ bl0 := List.mem_append_right _ hXi
      obtain ⟨a1, a2, a3, -⟩ := slot_heap hrt hX (o := 8 * n) (n := 8) hple (by decide)
      obtain ⟨c1, c2, c3, -⟩ := slot_heap hrt hI (o := 4 * j) (n := 4) hj (by decide)
      have hne : (h.p.ptr, 8 * h.p.cap.toNat) ≠ Xi := (List.nodup_append.mp hO.nd).2.2 _
        (List.mem_append_right _ (List.mem_append_left _ hXp)) _ hXi
      refine fresh_twoW he hl (A := c745) (mA := [(159, 1), (160, 24)]) rfl rfl hA (w1 := 131) (n1 := 8) (w2 := 132)
        (n2 := 4) rfl rfl (rs2_gOf (by decide)) (by decide) (by decide) ?_ (by rw [h131]; exact ⟨a1, a2, a3⟩)
        (by rw [h132]; exact ⟨c1, c2, c3⟩)
      rw [h131, h132]
      exact sub_apart hrt hX hI hne (by decide) (by decide) hple hj)
    (fun q hq ↦ by
      simp only [c586, both, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (BitVec.add_zero _).symm
      · exact (add64_comm _ _).trans (BitVec.add_zero _).symm
      · exact (BitVec.add_zero _).symm
      · exact (add64_comm _ _).trans (BitVec.add_zero _).symm)
  refine .done _ ⟨_, ?_, ?_, hB⟩
  · generalize gOf σPt (c745.envAt k g st.data) = g' at hk h64 h65 ⊢
    exact
      { g56 := (hk 56 (by decide) (by decide) (by decide)).trans hD.g56
        g57 := (hk 57 (by decide) (by decide) (by decide)).trans hD.g57
        g58 := (hk 58 (by decide) (by decide) (by decide)).trans hD.g58
        g59 := (hk 59 (by decide) (by decide) (by decide)).trans hD.g59
        g60 := (hk 60 (by decide) (by decide) (by decide)).trans hD.g60
        g61 := (hk 61 (by decide) (by decide) (by decide)).trans (hD.g61.trans (by rw [hnp, hn]))
        g62 := (hk 62 (by decide) (by decide) (by decide)).trans hD.g62
        g63 := (hk 63 (by decide) (by decide) (by decide)).trans hD.g63
        g64 := h64
        g65 := h65 }
  · generalize gOf σPt (c745.envAt k g st.data) = g' at hk h130 h162 h131 h132 ⊢
    exact
      { keep := fun q hq ↦ by
          unfold mixG
          by_cases h1 : 56 ≤ q ∧ q ≤ 65
          · rw [ite_eq_left h1]
          · rw [ite_eq_right h1, hk q (by omega) (by omega) (by omega)]
            exact hN.keep q hq (by omega)
        fin := (hk 120 (by decide) (by decide) (by decide)).trans hN.fin
        next := (hk 121 (by decide) (by decide) (by decide)).trans hN.next
        cnt := (hk 123 (by decide) (by decide) (by decide)).trans hN.cnt
        id := h130
        id' := h162
        pop := h131
        slot := h132 }

#guard_axioms c744_step
#guard_axioms c745_step

end

end ProverX64V3Clmul.Execute.ExecOnce
