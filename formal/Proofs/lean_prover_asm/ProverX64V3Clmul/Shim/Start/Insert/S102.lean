module

public import ProverX64V3Clmul.Shim.Start.Insert.S95

/-!
# The hint map's `insert`: a matching byte

`step102`: at a matching byte of the group (`c102`), the lowest; its bucket's key compared with
the key. The key found (139) is dead: the bucket is full (its byte is `h2`), so it holds a key of
the map (`Rep.full`), but the key is absent. Else the next matching byte (`c102`, the lowest bit
cleared) or the group's end (`c116`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

public section

variable [Host] {k : Nat} {c : Ctx}

theorem Grp.congr {p : Nat} {g g' : Nat → BitVec 64} (h : Grp c p g) (h27 : g' 27 = g 27)
    (h28 : g' 28 = g 28) : Grp c p g' := fun q hq ↦ by
  rcases (by omega : q / 8 = 0 ∨ q / 8 = 1) with e | e
  · rw [e, h27]; have := h q hq; rwa [e] at this
  · rw [e, h28]; have := h q hq; rwa [e] at this

/-- A word is its number. -/
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The matching byte's position `pos + b` as the code adds it. -/
theorem add_ctz_toNat (he : Facts c) {env : Env} {p R : Nat} {x : BitVec 64}
    (hx : x.toNat = p) (hp : p ≤ c.M) (h29 : env.vars 29 = BitVec.ofNat 64 R) (hR : R < 2 ^ 16)
    (hb : (BitVec.ofNat 32 R).ctz.toNat < 16) :
    (x + (Sym.un .ctz .W32 (v 29)).eval env).toNat = p + (BitVec.ofNat 32 R).ctz.toNat := by
  have hc := eval_ctz (X := v 29) (env := env) h29 hR
  have hM := he.M_lt
  rw [BitVec.toNat_add, hc, hx, Nat.mod_eq_of_lt (by omega)]

/-- **The bucket a matching byte names**, region 5 at `c102`. -/
theorem base102 {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c102 (P102 c) g st) :
    (c102.envAt k g st.data).base 5 = (keyBase (v 22) (v 29)).eval (c102.envAt k g st.data) := by
  have := hA.m.aliases _ _ _ (show c102.S.aliases.lookup keyEnd = some (5, 32) from rfl)
  show _ = BinOp.apply .sub .W64 (keyEnd.eval (c102.envAt k g st.data)) (BitVec.ofNat 64 32)
  rw [this, show BitVec.ofInt 64 (32 : Int) = BitVec.ofNat 64 32 from rfl]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_sub_cancel]

/-- **A matching byte's step**: the key found is dead; the next matching byte, or the group's
end. -/
theorem step102 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c102 (P102 c) g st) : Goal k c 2 g st := by
  obtain ⟨hgb, n, hpos, h22, hgrp, hlt, hne, hbits⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c102.envAt k g st.data with henv
  set pos := c.t.probeAt c.hs n with hposd
  have hpl : pos ≤ c.M := probeAt_le c.t c.hs n
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  have hv : env.vars = g := rfl
  set R := (g 29).toNat with hRd
  have h29 : env.vars 29 = BitVec.ofNat 64 R := by rw [hv, hRd, ofNat_toNat64]
  obtain ⟨hbit, hlow, hb16⟩ := ctz_spec hlt hne
  set b := (BitVec.ofNat 32 R).ctz.toNat with hbd
  have hidx : env.base 5 = bucketAt c.ctrl 32 ((pos + b) &&& c.M) := by
    rw [base102 hA, he.eval_keyBase (by rw [hv]; exact h20) (by rw [hv]; exact h21)]
    congr 2
    exact add_ctz_toNat he h22 hpl h29 hlt hb16
  have hil : (pos + b) &&& c.M ≤ c.M := Nat.and_le_right
  have hwinA : ∀ r b' n', 5 ≤ r → (c102.regions g)[r]? = some (b', n') → InBlk c b' n' :=
    win_one rfl (by
      rw [← envAt_base (k := k) (g := g) (d := st.data) (A := c102) (r := 5) (x := 33) (n := 4) rfl, hidx]
      exact (he.win_bucket hil).mono (by decide))
  refine At2.walk hp hA w102_eq ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The key found: dead.
    exfalso
    have hz : zK.eval env = true := hc.1
    obtain ⟨-, hbh2⟩ := hbits b hbit
    have hh := sipU32_lt c.k0 c.k1 c.key
    have hfull : c.t.Full ((pos + b) &&& c.M) := by
      have hlt' : (c.t.ctrl (pos + b)).toNat < 0x80 := by rw [hbh2]; exact h2_lt hh
      unfold Full
      rw [← he.rep.shape.ctrl_full hpl hb16 hlt']
      exact hlt'
    have hE := he.tab.elems _ hil hfull
    have hkI : env.load 5 0 4 = BitVec.ofNat 64 (c.t.key ((pos + b) &&& c.M)).toNat := by
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hidx, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      have hw : wordOf env.mem0 (bucketAt c.ctrl 32 ((pos + b) &&& c.M)) 4 =
          wordOf c.m0.dmem (bucketAt c.ctrl 32 ((pos + b) &&& c.M)) 4 :=
        wordOf_congr fun i hi ↦ he.bucket_same hs hil (by omega)
      have h1 := hE.1
      unfold u32At at h1
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
      rw [hw, h1]
    rw [eval_zK (eval_key32 (hA.fixed.regs .rdx)) (UInt32.toNat_lt _) hkI (UInt32.toNat_lt _)] at hz
    have hkey : c.key = c.t.key ((pos + b) &&& c.M) := UInt32.toNat_inj.mp (of_decide_eq_true hz)
    have := he.rep.full _ hil hfull
    rw [← hkey, he.absent] at this
    cases this
  · -- The next matching byte.
    set g' := gOf σ102 env with hg'
    have hk : ∀ j, σ102.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr hne
    have e29 : g' 29 = BitVec.ofNat 64 (R &&& (R - 1)) := by
      rw [hg', gOf_given rfl, eval_clrLow h29 hR1 hlt]
    have hand : R &&& (R - 1) < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left hlt
    have e29' : (g' 29).toNat = R &&& (R - 1) := by
      rw [e29, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hand (by decide))]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok102a)
    have hz : zB.eval env = true := hc.1
    rw [eval_zB h29 hR1 hlt] at hz
    have hne' : R &&& (R - 1) ≠ 0 := by simpa using hz
    refine .done _ (.inr ⟨2, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk102 cutOk102 rfl hA hm hpc ok102a rfl hg'.symm (fun q hq ↦ by cases hq)
        hwinA (win_one rfl ?_) (app_one (Or.inl rfl)) ?_ (fun q hq ↦ by simp [c102] at hq) ?_
      · have e33 : g' 33 = (keyBase (v 22) clrLow).eval env := by rw [hg', gOf_given rfl]
        rw [e33, he.eval_keyBase (by rw [hv]; exact h20) (by rw [hv]; exact h21)]
        exact (he.win_bucket Nat.and_le_right).mono (by decide)
      · intro q hq
        simp only [c102, List.mem_singleton] at hq
        subst hq
        rw [envAt_base (A := c102) (r := 5) (x := 33) (n := 4) rfl, hg', gOf_given rfl]
        show BinOp.apply .sub .W64 (g' 20) (BinOp.apply .shl .W64 (BinOp.apply .and .W64
          (BinOp.apply .add .W64 (g' 22) (UnOp.apply .ctz .W32 (g' 29))) (g' 21))
            (BitVec.ofNat 64 5)) =
          BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 20) (BinOp.apply .shl .W64
            (BinOp.apply .and .W64 (BinOp.apply .add .W64 (g 22)
              (UnOp.apply .ctz .W32 (clrLow.eval env))) (g 21)) (BitVec.ofNat 64 5)))
            (BitVec.ofNat 64 32) + BitVec.ofInt 64 32
        rw [hk 20 rfl, hk 21 rfl, hk 22 rfl, hg', gOf_given rfl,
          show BitVec.ofInt 64 (32 : Int) = BitVec.ofNat 64 32 from rfl]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.sub_add_cancel]
      · refine ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl), n,
          hpos.congr (hk 23 rfl) (hk 24 rfl) (hk 25 rfl), by rw [hk 22 rfl]; exact h22,
          hgrp.congr (hk 27 rfl) (hk 28 rfl), by rw [e29']; exact hand, by rw [e29']; exact hne',
          fun q hq ↦ ?_⟩
        rw [e29', testBit_and_sub_one hbit hlow, Bool.and_eq_true] at hq
        exact hbits q hq.1
    · simp only [μ, lvl, grpN, hk 23 rfl, e29']
      have := and_sub_one_lt hne
      omega
  · -- The group's end.
    have hg' : gOf [] env = g := funext fun j ↦ by rw [gOf_keep rfl]; rfl
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok102b)
    refine .done _ (.inr ⟨3, g, ?_, ?_⟩)
    · exact At2.edge' he cutOk102 cutOk116 rfl hA hm hpc ok102b rfl hg' (fun q hq ↦ by cases hq)
        hwinA (win_none rfl) (app_one (x := 0) (n := 0) (Or.inr rfl))
        (fun q hq ↦ by simp [c116] at hq) (fun q hq ↦ by simp [c116] at hq)
        ⟨hgb.carry hm.df hsame rfl rfl rfl rfl, n, hpos, h22, hgrp⟩
    · simp only [μ]
      omega

end

end ProverX64V3Clmul.Shim.Start.Insert
