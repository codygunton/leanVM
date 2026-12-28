module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopProbeI
import ProverX64V3Clmul.Pool.Fixups.FixValues
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the insert slot of a new name (735 to 744)

- `AtMid.edgeB`: `AtMid.edge` for a cut with a bound of its own;
- `mirror_alg`: the mirror's offset;
- `to_ins`: to 744 (`InsG`), from the slot's control byte;
- `c735_step`, `c782_step`, `c786_step`: a full bucket replaced by the first group's first special byte (`fixup`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **At 744**: the insert slot `i` (ghost 148), its mirror's offset (152), its old byte, `EMPTY` (154), the stream's
index `n` (155), and the slot's control byte (region 12, ghost 158). -/
structure InsG (h : StrHdr) (s : String) (n i : Nat) (g : Nat → BitVec 64) : Prop where
  le : i ≤ h.t.mask
  nf : ¬ h.t.Full i
  slot : g 148 = BitVec.ofNat 64 i
  mir : g 152 + BitVec.ofNat 64 16 = BitVec.ofNat 64 (mirrorPos h.t.mask i)
  old : g 154 = BitVec.ofNat 64 255
  id : g 155 = BitVec.ofNat 64 n
  win : g 158 = h.ctrl + BitVec.ofNat 64 i
  ins : h.t.findInsertSlot (strFoldHash s) = some i

/-- **At 786**: the fixed-up slot `i` (ghost 153), its control byte (region 12, ghost 146). -/
structure FixI (h : StrHdr) (s : String) (i : Nat) (g : Nat → BitVec 64) : Prop where
  le : i ≤ h.t.mask
  nf : ¬ h.t.Full i
  slot : g 153 = BitVec.ofNat 64 i
  win : g 146 = h.ctrl + BitVec.ofNat 64 i
  ins : h.t.findInsertSlot (strFoldHash s) = some i

/-- The control byte loaded. -/
abbrev byteS : Sym := .un (.zext .W8) .W32 (.load 12 0 1)

end

public section

/-- **The mirror's position.** -/
theorem mirror_alg {i m b : Nat} (hb : m + 1 = 2 ^ b) (hlt : m < 2 ^ 63) :
    ((BitVec.ofNat 64 i + BitVec.ofNat 64 18446744073709551600) &&& BitVec.ofNat 64 m) + BitVec.ofNat 64 16 =
      BitVec.ofNat 64 (mirrorPos m i) := by
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 64 < 2 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, hq⟩ : 2 ^ b ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hb64
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hq; simp at hq
  have h1 : (i + 18446744073709551600) &&& m = (i + 16 * m) % (m + 1) := by
    rw [show m = 2 ^ b - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ b - 1 + 1 = 2 ^ b by omega]
    have h2 : i + 18446744073709551600 + 2 ^ b * 16 = i + 16 * (2 ^ b - 1) + 2 ^ b * q := by
      rw [← hq]
      omega
    have h3 := congrArg (· % 2 ^ b) h2
    simp only [Nat.add_mul_mod_self_left] at h3
    exact h3
  rw [← BitVec.ofNat_add, and_ofNat, h1, ← BitVec.ofNat_add]
  rfl

section
variable [Kraken.Labels] {E : Env}

/-- **The control byte `b`, loaded.** -/
theorem byteS_eval {a : BitVec 64} {b : UInt8} (hb : E.base 12 = a) (h : E.mem0.get? a = some b) :
    byteS.eval E = BitVec.ofNat 64 b.toNat := by
  refine ProverX64V3Clmul.Pool.Fixups.eval_zext8 ?_ (UInt8.toNat_lt _)
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, wordOf, List.range_one, List.map_singleton, List.sum_singleton,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, h]
  simp

/-- `jns`: the control byte's top bit. -/
theorem jns_eval {b : UInt8} (h : byteS.eval E = BitVec.ofNat 64 b.toNat) :
    (SBool.not (.msb .W8 (.bin .and .W8 byteS byteS))).eval E = decide (b.toNat < 0x80) := by
  have hb := UInt8.toNat_lt b
  have h1 : low .W8 ((Sym.bin .and .W8 byteS byteS).eval E) = BitVec.ofNat 8 b.toNat := by
    show low .W8 (BinOp.apply .and .W8 (byteS.eval E) (byteS.eval E)) = _
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, BitVec.and_self, toNat_low, toNat_ext, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [SBool.eval, h1]
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, ← decide_not]
  apply decide_eq_decide.mpr
  show ¬ (2 ^ (8 - 1) ≤ b.toNat) ↔ _
  omega

omit [Kraken.Labels] in
/-- The stream's index. -/
theorem pred32 {n : Nat} (h32 : n + 1 < 2 ^ 32) :
    BinOp.apply .sub .W32 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, toNat_ext, toNat_low, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

/-- A 16-aligned base satisfies its bound. -/
theorem align_base {r : Nat} (h : (E.base r).toNat % 16 = 0) :
    ((alignFact r 16).1.eval E).toNat < (alignFact r 16).2 := by
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero,
    show (16 - 1) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

end

variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64}
  {st st' : MachineState} {e p : BitVec 64} {s : String} {v nS nP n i : Nat}

/-- **A leaf that writes the frame alone**, to a cut with bounds past `frameAl`. -/
theorem AtMid.edgeB (he : Entry c) (hO : MidOk c bl0 M0 h ss.length ps.length tm) {A B : Cut2}
    {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA) (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0)
    (hdB : B.dirty = lim0) (hbA : ∀ q ∈ frameAl, q ∈ A.bounds) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true) {S : SState}
    (hk : edgeOk2 σ A B 12 S lim0 = true) (hA : AtMid k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : ∀ σ', c.fr.RtNow σ' (h.blocks ++ bl0) st'.data →
      Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hbB : ∀ q ∈ B.bounds, q ∈ frameAl ∨ (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtMid k c D B g0 g1 bl0 M0 e p s v h ss ps (gOf σ (A.envAt k g st.data)) st' := by
  have hall : ∀ q ∈ σ, 124 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hlow : ∀ j < 124, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 124) (fun q hq ↦ (hall q hq).1) hj
  exact ⟨hA.new.of fun i hi _ ↦ hlow i hi, hA.mid.of fun i _ hi ↦ hlow i (by omega),
    edge_B he hrsA hrsB hdA hdB hbA
      (List.all_eq_true.mpr fun q hq ↦ decide_eq_true (by have := hall q hq; omega)) (wl := [])
      (by rw [List.append_nil]; exact hk) hA.at' hA.at'.p hm hpc (fun q hq ↦ by cases hq)
      (fun hs ↦ hO.heldM rfl rfl _ _ (fun a ha ↦ hs a ha fun ⟨_, hq, _⟩ ↦ by cases hq) hA.at'.p.mem) hfr hbB hal⟩

/-- The mask of a table with a block. -/
theorem MidOk.maskLt (hO : MidOk c bl0 M0 h nS nP tm) {σ' : RtState} {d : MachineData}
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d) : 24 * (h.t.mask + 1) < 2 ^ 64 := by
  have hnw : NoWrap _ _ := (hrt.handed _ (mem_t (bl0 := bl0) hO.tblk)).2.1
  unfold NoWrap HashTable.ctrlOff at hnw
  dsimp only at hnw
  omega

/-- **To 744**, from a cut at the slot `i`'s control byte, `i` in the ghost `x`. -/
theorem to_ins (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hn : ss.length = n + 1) {A : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA) (hdA : A.dirty = lim0)
    (hbA : A.bounds = frameAl) (hlb : A.labels = labels2) {x : Nat}
    (hσ : ((σIn x).all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true)
    (hσ2 : (rs2.all fun q ↦ ((σIn x).lookup q.1).isNone) = true) {S : SState}
    (hk : edgeOk2 (σIn x) A c744 12 S lim0 = true) (hA : AtMid k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c744.i))
    (hx : g x = BitVec.ofNat 64 i) (hb : (A.envAt k g st.data).base 12 = h.ctrl + BitVec.ofNat 64 i)
    (hle : i ≤ h.t.mask) (hnf : ¬ h.t.Full i) (hs : h.t.findInsertSlot (strFoldHash s) = some i) :
    ∃ g', InsG h s n i g' ∧ AtMid k c D c744 g0 g1 bl0 M0 e p s v h ss ps g' st' := by
  have hP := hA.at'.p
  obtain ⟨σ1, hrt⟩ := hP.rt
  have hmask := hO.maskLt hrt
  obtain ⟨b, hb2⟩ := hO.rep.pow2
  have h158 : gOf (σIn x) (A.envAt k g st.data) 158 = h.ctrl + BitVec.ofNat 64 i := by
    show BinOp.apply .add .W64 (g 62) (g x) = _
    rw [hA.mid.g62, hx]
    simp only [BinOp.apply, low_W64, ext_W64]
  have h152 : gOf (σIn x) (A.envAt k g st.data) 152 + BitVec.ofNat 64 16 =
      BitVec.ofNat 64 (mirrorPos h.t.mask i) := by
    have h1 : gOf (σIn x) (A.envAt k g st.data) 152 =
        (BitVec.ofNat 64 i + BitVec.ofNat 64 18446744073709551600) &&& BitVec.ofNat 64 h.t.mask := by
      show BinOp.apply .and .W64 (BinOp.apply .add .W64 (g x) (BitVec.ofNat 64 18446744073709551600)) (g 63) = _
      rw [hA.mid.g63, hx]
      simp only [BinOp.apply, low_W64, ext_W64]
    rw [h1]
    exact mirror_alg hb2 (by omega)
  have h154 : gOf (σIn x) (A.envAt k g st.data) 154 = BitVec.ofNat 64 255 := by
    refine (gOf_at (x := byteS) rfl).trans ?_
    rw [byteS_eval hb (hP.mem.2.tab.bytes i (by unfold HashTable.ctrlLen; omega)),
      noDel_empty hO.rep hO.noDel hle hnf]
    rfl
  have h155 : gOf (σIn x) (A.envAt k g st.data) 155 = BitVec.ofNat 64 n := by
    show BinOp.apply .sub .W32 (g 58) (BitVec.ofNat 64 1) = _
    rw [hA.mid.g58, hn]
    exact pred32 (hn ▸ hO.s32)
  refine ⟨_, ⟨hle, hnf, (gOf_at (E := A.envAt k g st.data) (x := .var x) rfl).trans hx, h152, h154, h155, h158, hs⟩,
    hA.edge he hO (mB := [(158, 1)]) hrsA rfl hdA rfl hbA rfl hσ hk hm hpc (fun σ' hrt ↦ ?_) fun q hq ↦ ?_⟩
  · obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (q := i) (n := 1) (by omega) (by decide)
    rw [← h158] at w1 w2 w3
    exact fresh_blk he hl hrsA hlb hA.at' (w := 158) rfl rfl (rs2_gOf hσ2) (by decide) w1 w2 w3
  · simp only [c744, both, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (BitVec.add_zero _).symm
    · exact (add64_comm _ _).trans (BitVec.add_zero _).symm

/-- **735's step**: the bucket's byte; a full bucket, to the first group (782), another, to the insert (744). -/
theorem c735_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hn : ss.length = n + 1) (hG : BktI h s i g) (hA : AtMid k c D c735 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (h.t.Full i ∧ ∃ g', AtMid k c D c782 g0 g1 bl0 M0 e p s v h ss ps g' st') ∨
      ∃ i' g', InsG h s n i' g' ∧ AtMid k c D c744 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  have hP := hA.at'.p
  obtain ⟨k0, k1⟩ := ok_c735
  have hle := hG.le
  have b12 : (c735.envAt k g st.data).base 12 = h.ctrl + BitVec.ofNat 64 i :=
    (Env.base_eq (show (c735.envAt k g st.data).regions[12]? = some (g 146, 1) from rfl)).trans hG.win
  have hj := jns_eval (byteS_eval (E := c735.envAt k g st.data) b12
    (hP.mem.2.tab.bytes i (by unfold HashTable.ctrlLen; omega)))
  refine At2.walk hp hA.at' wk735 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · refine .done _ (.inl ⟨of_decide_eq_true (hj.symm.trans hc.1), _, hA.edgeB he hO (A := c735) (B := c782)
      (mA := [(146, 1)]) (mB := [(62, 16)]) rfl rfl rfl rfl (fun _ hq ↦ hq) (σ := []) rfl k0 hm hpc
      (fun σ' hrt ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_⟩)
    · obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (q := 0) (n := 16) (by omega) (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hA.mid.g62] at w1 w2 w3
      exact fresh_blk he hl (A := c735) (more := [(146, 1)]) rfl rfl hA.at' (w := 62) rfl rfl (fun _ _ ↦ rfl)
        (by decide) w1 w2 w3
    · rcases List.mem_append.mp hq with hq | hq
      · exact .inl hq
      · obtain rfl := List.mem_singleton.mp hq
        exact .inr (align_base (by
          rw [Env.base_eq (b := g 62) (n := 16) rfl, hA.mid.g62]
          exact hO.al))
    · obtain rfl := List.mem_singleton.mp hq
      exact (BitVec.add_zero _).symm
  · have hnf : ¬ h.t.Full i := of_decide_eq_false (hj.symm.trans hc.1)
    have hs := hG.ins
    rw [show h.t.fixup i = i from ite_eq_right hnf] at hs
    obtain ⟨g', h1, h2⟩ := to_ins he hl hO hn (A := c735) (mA := [(146, 1)]) rfl rfl rfl rfl (x := 145) (by decide)
      (by decide) k1 hA hm hpc hG.slot b12 hle hnf hs
    exact .done _ (.inr ⟨i, g', h1, h2⟩)

/-- **782's step**: the first group's first special byte. -/
theorem c782_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hf : h.t.Full i) (hs : h.t.findInsertSlot (strFoldHash s) = some (h.t.fixup i))
    (hA : AtMid k c D c782 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ i' g', FixI h s i' g' ∧ AtMid k c D c786 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  have hP := hA.at'.p
  have b12 : (c782.envAt k g st.data).base 12 = h.ctrl :=
    (Env.base_eq (show (c782.envAt k g st.data).regions[12]? = some (g 62, 16) from rfl)).trans hA.mid.g62
  obtain ⟨f0, f1⟩ := sp_first (E := c782.envAt k g st.data) (r := 12) (t := h.t) (pos := 0) b12 fun q hq ↦ by
    rw [Nat.zero_add]
    exact hP.mem.2.tab.bytes q (by unfold HashTable.ctrlLen; omega)
  obtain ⟨hle, hnf, -⟩ := hO.rep.findInsertSlot_spec hs
  have hfx : h.t.fixup i = (h.t.firstSpecial 0).getD 0 := ite_eq_left hf
  have hR : ((spS 12).eval (c782.envAt k g st.data)).toNat ≠ 0 := fun h0 ↦ by
    have h1 := f0 h0
    rw [hfx, h1] at hnf
    exact hnf (RawTable.firstSpecial_none h1 0 (by decide))
  have hcz : h.t.fixup i = cz ((spS 12).eval (c782.envAt k g st.data)).toNat := by
    rw [hfx, (f1 hR).1]
    rfl
  have h153 : gOf [(153, Sym.un .ctz .W32 (spS 12)), (146, .bin .add .W64 (.var 62) (.un .ctz .W32 (spS 12)))]
      (c782.envAt k g st.data) 153 = BitVec.ofNat 64 (h.t.fixup i) := by
    rw [hcz]
    exact (gOf_at rfl).trans (eval_cz _)
  have h146 : gOf [(153, Sym.un .ctz .W32 (spS 12)), (146, .bin .add .W64 (.var 62) (.un .ctz .W32 (spS 12)))]
      (c782.envAt k g st.data) 146 = h.ctrl + BitVec.ofNat 64 (h.t.fixup i) := by
    refine (gOf_at (x := .bin .add .W64 (.var 62) (.un .ctz .W32 (spS 12))) rfl).trans ?_
    show BinOp.apply .add .W64 (g 62) ((Sym.un .ctz .W32 (spS 12)).eval (c782.envAt k g st.data)) = _
    rw [eval_cz, ← hcz, hA.mid.g62]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine At2.walk hp hA.at' wk782 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ ⟨_, _, ⟨hle, hnf, h153, h146, hs⟩, hA.edgeB he hO (A := c782) (B := c786) (mA := [(62, 16)])
      (mB := [(146, 1)]) rfl rfl rfl rfl (fun _ hq ↦ List.mem_append_left _ hq) (by decide) ok_c782 hm hpc
      (fun σ' hrt ↦ ?_) (fun _ hq ↦ .inl hq) fun q hq ↦ ?_⟩, trivial⟩
  · obtain ⟨w1, w2, w3⟩ := ctl_win hrt hO (q := h.t.fixup i) (n := 1) (by omega) (by decide)
    rw [← h146] at w1 w2 w3
    exact fresh_blk he hl (A := c782) (more := [(62, 16)]) rfl rfl hA.at' (w := 146) rfl rfl (rs2_gOf (by decide))
      (by decide) w1 w2 w3
  · simp only [c786, both, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (BitVec.add_zero _).symm
    · exact (add64_comm _ _).trans (BitVec.add_zero _).symm

/-- **786's step**: the slot's byte, to the insert (744). -/
theorem c786_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hn : ss.length = n + 1) (hG : FixI h s i g) (hA : AtMid k c D c786 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', InsG h s n i g' ∧ AtMid k c D c744 g0 g1 bl0 M0 e p s v h ss ps g' st') st := by
  have b12 : (c786.envAt k g st.data).base 12 = h.ctrl + BitVec.ofNat 64 i :=
    (Env.base_eq (show (c786.envAt k g st.data).regions[12]? = some (g 146, 1) from rfl)).trans hG.win
  exact At2.walk hp hA.at' wk786 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦
    .done _ (to_ins he hl hO hn (A := c786) (mA := [(146, 1)]) rfl rfl rfl rfl (x := 153) (by decide) (by decide)
      ok_c786 hA hm hpc hG.slot b12 hG.le hG.nf hG.ins), trivial⟩

/-- **The insert slot**, from 735 to 744. -/
theorem fix_slot (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hn : ss.length = n + 1) (hG : BktI h s i g) (hA : AtMid k c D c735 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ i' g', InsG h s n i' g' ∧ AtMid k c D c744 g0 g1 bl0 M0 e p s v h ss ps g' st') st :=
  (c735_step hp he hl hO hn hG hA).bind fun _ h1 ↦ h1.elim
    (fun ⟨hf, _, hA'⟩ ↦ (c782_step hp he hl hO hf hG.ins hA').bind fun _ ⟨i', _, hG', hA'⟩ ↦
      (c786_step hp he hl hO hn hG' hA').mono fun _ ⟨g', h1⟩ ↦ ⟨i', g', h1⟩)
    fun h1 ↦ .done _ h1

#guard_axioms fix_slot

end

end ProverX64V3Clmul.Execute.ExecOnce
