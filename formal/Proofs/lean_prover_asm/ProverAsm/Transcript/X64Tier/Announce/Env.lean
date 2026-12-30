module

public import ProverAsm.Transcript.X64Tier.Announce.State
public import ProverAsm.Transcript.X64Tier.Announce.Walks
public import Elf.X64.Sym.Cfg.Frame

/-!
# `announce_public` inlined into `cpu::prove_execution`: the cuts' environments and the sponge's store

- `gS`, `ev`: the ghosts, and the values of the cuts' registers and words, which read no memory (`ev_eval`);
- `RegsHold`, `WordsHold`: the registers and the frame's words of a site;
- `cutF_wf`, `cutF_match`: a cut with the frame region alone;
- `sizeE`: the scalar of a size, its 24 bytes three words (`sizeE_byte`);
- `fs_stored`: a site's store makes the state that of the sponge that observed the scalar.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The ghosts of a site: the frame region's base (17), the proof's length (28), the 24 bytes after the proof's (29),
the scalars (20 to 27). -/
def gS (m0 : MachineData) (v : Nat → BitVec 64) (len slot : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m0 else if j = 28 then len else if j = 29 then slot else v j

/-- The value of a simple term. -/
def ev (m0 : MachineData) (v : Nat → BitVec 64) : Sym → BitVec 64
  | .var j => v j
  | .ptr _ o => Fragment.fragBase m0 + BitVec.ofInt 64 o
  | .lit n => BitVec.ofNat 64 n
  | _ => 0

/-- The registers `qs` hold their values. -/
def RegsHold (m0 : MachineData) (v : Nat → BitVec 64) (qs : List (Reg64 × Sym)) (d : MachineData) : Prop :=
  ∀ q ∈ qs, d.regs.get64 q.1 = ev m0 v q.2

/-- The frame's words `ws` hold their values. -/
def WordsHold (m0 : MachineData) (v : Nat → BitVec 64) (ws : List Write) (d : MachineData) : Prop :=
  ∀ w ∈ ws, ∀ i < 8, d.dmem.get? (frameAt m0 (w.off - 8 + i)) = some (byteOf (ev m0 v w.v) i)

section
variable [Kraken.Labels] {env : Env} {m0 : MachineData} {v : Nat → BitVec 64} {len slot : BitVec 64}

/-- A simple term's value in a site's environment. -/
theorem ev_eval (hv : ∀ j, (Sym.var j).eval env = gS m0 v len slot j) (h0 : env.base 0 = Fragment.fragBase m0)
    {q : Sym} (hq : simple q = true) : q.eval env = ev m0 v q := by
  cases q with
  | var j =>
    simp only [simple, Bool.and_eq_true, decide_eq_true_eq] at hq
    rw [hv, gS, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  | ptr r o =>
    simp only [simple, beq_iff_eq] at hq
    subst hq
    show env.base 0 + BitVec.ofInt 64 o = _
    rw [h0]
    rfl
  | lit n => rfl
  | _ => simp [simple] at hq

/-- The registers of a leaf, in a site's environment. -/
theorem regs_of_leaf (hv : ∀ j, (Sym.var j).eval env = gS m0 v len slot j) (h0 : env.base 0 = Fragment.fragBase m0)
    {T : SState} {d : MachineData} (hm : Match env T d) {qs : List (Reg64 × Sym)} (h : regsIn T qs = true)
    (hs : ∀ q ∈ qs, simple q.2 = true) : RegsHold m0 v qs d := fun q hq =>
  (hm.regs _ _ (by simpa using List.all_eq_true.mp h q hq)).trans (ev_eval hv h0 (hs q hq))

end

/-! ## The cut with the frame region alone -/

section
variable [Host] {k : Nat} {m0 d : MachineData} {v : Nat → BitVec 64} {len slot : BitVec 64} {i ret : Nat}
  {regs : List (Reg64 × Sym)} {words : List Write}

theorem cutF_regions :
    ((cutF i regs words ret).envAt k (gS m0 v len slot) d).regions = [(Fragment.fragBase m0, 2896)] := rfl

theorem cutF_wf (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    (hmap : ∀ i < 2896, (d.dmem.get? (Fragment.fragBase m0 + BitVec.ofNat 64 i)).isSome) :
    ((cutF i regs words ret).envAt k (gS m0 v len slot) d).WFRo := by
  have hfb := Fragment.fragBase_toNat h8
  refine ⟨fun r b n hr => ?_, fun r b n hr => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩ <;> rw [cutF_regions] at hr
  · match r, hr with
    | 0, hr => cases hr; unfold NoWrap at hnw; omega
  · match r, hr with
    | 0, hr => cases hr; exact hmap
  · rw [cutF_regions] at hr'
    match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne

/-- **A state is at a cut with the frame region alone** when its registers and words hold. -/
theorem cutF_match (hr : RegsHold m0 v (rspR :: regs) d) (hsr : ∀ q ∈ regs, simple q.2 = true)
    (hw : WordsHold m0 v words d) (hsw : ∀ w ∈ words, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ simple w.v = true) :
    Match ((cutF i regs words ret).envAt k (gS m0 v len slot) d) (cutF i regs words ret).S d := by
  have hv : ∀ j, (Sym.var j).eval ((cutF i regs words ret).envAt k (gS m0 v len slot) d) = gS m0 v len slot j :=
    fun _ => rfl
  have h0 : ((cutF i regs words ret).envAt k (gS m0 v len slot) d).base 0 = Fragment.fragBase m0 := rfl
  refine Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) (fun q hq => by simp [cutF] at hq)
    (fun q hq => by simp [cutF] at hq) (fun q hq => by simp [cutF] at hq) (fun q hq => by simp [cutF] at hq)
  · refine (hr q hq).trans (ev_eval hv h0 ?_).symm
    rcases List.mem_cons.mp hq with rfl | hq
    · rfl
    · exact hsr q hq
  · obtain ⟨hr0, hn, ho, hs⟩ := hsw w hw'
    rw [hn] at hj
    have h1 := hw w hw' j hj
    rw [show w.off - 8 + j = w.off + j - 8 by omega, ← Init.frag_at m0 (by omega)] at h1
    rw [hr0]
    exact h1.trans (congrArg (fun x => some (byteOf x j)) (ev_eval hv h0 hs).symm)

end

/-! ## A size as a scalar -/

theorem word_bytes (w : UInt64) : (ofK (K.ofLane w)).toBytes = [w, 0, 0].flatMap wordBytes := by
  change wordBytes w ++ wordBytes 0 ++ wordBytes 0 = _
  simp

theorem sizeE_bytes (x : BitVec 64) : (sizeE x).toBytes = [UInt64.ofBitVec x, 0, 0].flatMap wordBytes :=
  word_bytes _

theorem sizeE_length (x : BitVec 64) : (sizeE x).toBytes.length = 24 := by
  rw [sizeE_bytes, Init.length_words]
  rfl

/-- Byte `i` of word `t` of a size's scalar. -/
theorem sizeE_byte (x : BitVec 64) {t i : Nat} (ht : t < 3) (hi : i < 8) :
    (sizeE x).toBytes.getD (8 * t + i) 0 = byteOf (if t = 0 then x else 0#64) i := by
  rw [sizeE_bytes, List.getD_eq_getElem?_getD, Init.getElem?_words [UInt64.ofBitVec x, 0, 0] t i ht hi]
  match t, ht with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-! ## The Fiat-Shamir state's tag, count and store -/

/-- A word in memory, byte by byte. -/
theorem word_byte {d : DataMem} {a : BitVec 64} {w : UInt64} (h : BytesAt d a (wordBytes w)) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf w.toBitVec i) := by
  have h' : BytesAt d a ([w].flatMap wordBytes) := by simpa using h
  simpa using Init.word_of_table h' (t := 0) (by simp) hi

/-- The state's known words: a zero tag and the count. -/
theorem fs_words {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hg : s.ground = none) :
    (∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 0) i)) ∧
      ∀ i < 8, d.get? (a + BitVec.ofNat 64 (232 + i)) = some (byteOf (BitVec.ofNat 64 s.pending.length) i) := by
  obtain ⟨B, hB, hat⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · refine word_byte (w := 0) (fun i hi => ?_) hi
    simp only [← take_tag hB hg] at hi ⊢
    rw [List.length_take] at hi
    rw [hat i (by omega), List.getElem_take]
  · have := BytesAt.drop hat 232
    rw [drop_count hB] at this
    rw [← addr_add]
    exact word_byte this hi

/-- **The store of a site**: the state is that of the sponge that observed the scalar. -/
theorem fs_stored [Kraken.Labels] {env : Env} {m0 : MachineData}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896))
    {T : SState} {d : MachineData} (hm : Match env T d) {s : Site} (hs : storedIn s T = true) {x : BitVec 64}
    (hx : (Sym.var s.val).eval env = x) {sponge : Sponge} (hfs : FsAt env.mem0 (frameAt m0 960) sponge)
    (hn : sponge.pending.length = s.n) (h4 : s.n < 4) (hmap : Mapped d.dmem (frameAt m0 960) 240) :
    FsAt d.dmem (frameAt m0 960) (observed sponge (sizeE x)) := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  have haddr : ∀ j, frameAt m0 960 + BitVec.ofNat 64 j = Fragment.fragBase m0 + BitVec.ofNat 64 (968 + j) := fun j => by
    rw [Init.frame_add, Init.frag_at m0 (by omega), show 968 + j - 8 = 960 + j by omega]
  refine ⟨NativeRustcX64.bytesOf d.dmem (frameAt m0 960) 240,
    stateBytes_stored (env := env) (count := .lit (s.n + 1)) (x0 := .var s.val) (x1 := .lit 0) (x2 := .lit 0)
      hB hn h4 (fun j hj => ?_) rfl (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_), bytesAt_bytesOf hmap⟩
  · have hfw : findWrite 0 (968 + j) T.mem = stored (.lit (s.n + 1)) (.var s.val) (.lit 0) (.lit 0) s.n j := by
      simpa using List.all_eq_true.mp hs j (List.mem_range.mpr hj)
    rw [haddr, hm.mem 0 _ _ h0 (968 + j) (by omega), getD_memByte, hfw, ← haddr, hat j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  · rw [hx]
    have := sizeE_byte x (t := 0) (by decide) ht
    rw [show 8 * 0 + t = t by omega] at this
    exact this.symm
  · exact (sizeE_byte x (t := 1) (by decide) ht).symm
  · exact (sizeE_byte x (t := 2) (by decide) ht).symm

end

end ProverAsm.Transcript.X64Tier.Announce
