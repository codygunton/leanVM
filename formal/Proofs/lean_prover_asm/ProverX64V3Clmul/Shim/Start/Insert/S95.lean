module

public import ProverX64V3Clmul.Shim.Start.Insert.Step0

/-!
# The hint map's `insert`: the probe's head and its matching bytes

- `step95`: at a group (`c95`), its bytes loaded; to its matching bytes (`c102`) or, without any,
  to its end (`c116`).
- `step102`: at a matching byte, its bucket's key compared: the key found (139) is dead, the key
  absent; then the next matching byte (`c102`, fewer left) or the group's end (`c116`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Isa.IsaRHintInsert (code)
open ProverX64V3Clmul.Pool.Fixups (byteV movmsk_cmpeq_lt)

public section

variable [Host] {k : Nat} {c : Ctx}

/-- The group's base at the head: `ctrl` plus its position. -/
theorem base95 (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c95 (P95 c) g st) {p : Nat}
    (h20 : g 20 = c.ctrl) (h21 : g 21 = BitVec.ofNat 64 c.M) (hp : (g 22).toNat &&& c.M = p) :
    (c95.envAt k g st.data).base 5 = c.ctrl + BitVec.ofNat 64 p := by
  have := hA.m.aliases _ _ _
    (show c95.S.aliases.lookup (.bin .add .W64 (v 20) (.bin .and .W64 (v 22) (v 21))) = some (5, 0)
      from rfl)
  have e : (Sym.bin .add .W64 (v 20) (.bin .and .W64 (v 22) (v 21))).eval (c95.envAt k g st.data) =
      g 20 + (g 22 &&& g 21) := by
    show BinOp.apply .add .W64 (g 20) (BinOp.apply .and .W64 (g 22) (g 21)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at this
  rw [← this, h20, h21]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [he.and_mask, hp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← hp]
  exact Nat.lt_of_le_of_lt Nat.and_le_left (g 22).isLt

/-- **The head's step**: the group's bytes loaded, to its matching bytes or its end. -/
theorem step95 (hp : Placed code k) (he : Facts c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (Hp c) c95 (P95 c) g st) : Goal k c 1 g st := by
  obtain ⟨hgb, n, hpos, hpm⟩ := hA.p
  have hgb' := hgb
  obtain ⟨hdf, hso, h20, h21, h26, h31⟩ := hgb'
  set env := c95.envAt k g st.data with henv
  set pos := c.t.probeAt c.hs n with hposd
  have hpl : pos ≤ c.M := probeAt_le c.t c.hs n
  have hb5 : env.base 5 = c.ctrl + BitVec.ofNat 64 pos := base95 he hA h20 h21 hpm
  have hs : SameOutside c.m0.dmem env.mem0 (FrW c) := hso
  have hv : env.vars = g := rfl
  refine At2.walk hp hA w95_eq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No byte is `h2`: the group's end.
    set g' := gOf σ95a env with hg'
    have hk : ∀ j, σ95a.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e22 : g' 22 = g 22 &&& g 21 := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .and .W64 (g 22) (g 21) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok95a)
    refine .done _ (.inr ⟨3, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk95 cutOk116 rfl hA hm hpc ok95a rfl hg'.symm (fun q hq ↦ by cases hq)
        (win_one rfl ?_) (win_none rfl) (app_one (x := 0) (n := 0) (Or.inr rfl))
        (fun q hq ↦ by simp [c116] at hq) (fun q hq ↦ by simp [c116] at hq) ?_
      · have := (envAt_base (k := k) (A := c95) (g := g) (d := st.data) (r := 5) (x := 30) (n := 16) rfl)
        rw [← this, hb5]
        exact he.win_ctrl (by decide) (by omega)
      · refine ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl), n,
          hpos.congr (hk 23 rfl) (hk 24 rfl) (hk 25 rfl), ?_, ?_⟩
        · rw [e22, h21, he.and_mask]
          exact hpm
        · exact he.grp hs hb5 hpl (by rw [hg', gOf_given rfl]) (by rw [hg', gOf_given rfl])
    · simp only [μ, lvl, grpN, hk 23 rfl]
      omega
  · -- A byte is `h2`: its bucket.
    set g' := gOf σ95b env with hg'
    have hk : ∀ j, σ95b.lookup j = none → g' j = g j := fun j h ↦ by rw [hg', gOf_keep h]; rfl
    have e22 : g' 22 = g 22 &&& g 21 := by
      rw [hg', gOf_given rfl]
      show BinOp.apply .and .W64 (g 22) (g 21) = _
      simp only [BinOp.apply, low_W64, ext_W64]
    have e29 : g' 29 = grpMsk.eval env := by rw [hg', gOf_given rfl]
    have e33 : g' 33 = (keyBase (.bin .and .W64 (v 22) (v 21)) grpMsk).eval env := by
      rw [hg', gOf_given rfl]
    have e22' : (g' 22).toNat = pos := by rw [e22, h21, he.and_mask]; exact hpm
    have hlt : (grpMsk.eval env).toNat < 2 ^ 16 := movmsk_cmpeq_lt _ _
    have hne : (grpMsk.eval env).toNat ≠ 0 := by
      have h1 : zX.eval env = false := hc.1
      rw [zX, eval_zero16 hlt] at h1
      simpa using h1
    have hsame := same_of_nil hm hA.wf (edgeOk2_writes ok95b)
    have hkey : g' 33 = bucketAt c.ctrl 32 ((g' 22 + (Sym.un .ctz .W32 (v 29)).eval
        (c102.envAt k g' st'.data)).toNat &&& c.M) := by
      rw [e33, he.eval_keyBase (by rw [hv]; exact h20) (by rw [hv]; exact h21), e22]
      show _ = bucketAt _ _ ((_ + UnOp.apply .ctz .W32 (g' 29)).toNat &&& _)
      rw [e29]
      rfl
    refine .done _ (.inr ⟨2, g', ?_, ?_⟩)
    · refine At2.edge' he cutOk95 cutOk102 rfl hA hm hpc ok95b rfl hg'.symm (fun q hq ↦ by cases hq)
        (win_one rfl ?_) (win_one rfl ?_) (app_one (Or.inl rfl)) ?_
        (fun q hq ↦ by simp [c102] at hq) ?_
      · have := (envAt_base (k := k) (A := c95) (g := g) (d := st.data) (r := 5) (x := 30) (n := 16) rfl)
        rw [← this, hb5]
        exact he.win_ctrl (by decide) (by omega)
      · rw [hkey]
        exact (he.win_bucket Nat.and_le_right).mono (by decide)
      · intro q hq
        simp only [c102, List.mem_singleton] at hq
        subst hq
        show (keyEnd).eval (c102.envAt k g' st'.data) =
          (c102.envAt k g' st'.data).base 5 + BitVec.ofInt 64 32
        rw [envAt_base (A := c102) (r := 5) (x := 33) (n := 4) rfl, e33]
        show BinOp.apply .sub .W64 (g' 20) (BinOp.apply .shl .W64 (BinOp.apply .and .W64
          (BinOp.apply .add .W64 (g' 22) (UnOp.apply .ctz .W32 (g' 29))) (g' 21))
            (BitVec.ofNat 64 5)) =
          BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 20) (BinOp.apply .shl .W64
            (BinOp.apply .and .W64 (BinOp.apply .add .W64 (BinOp.apply .and .W64 (g 22) (g 21))
              (UnOp.apply .ctz .W32 (grpMsk.eval env))) (g 21)) (BitVec.ofNat 64 5)))
            (BitVec.ofNat 64 32) + BitVec.ofInt 64 32
        rw [hk 20 rfl, hk 21 rfl, e29, e22,
          show BitVec.ofInt 64 (32 : Int) = BitVec.ofNat 64 32 from rfl]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.sub_add_cancel]
      · refine ⟨hgb.carry hm.df hsame (hk 20 rfl) (hk 21 rfl) (hk 26 rfl) (hk 31 rfl), n,
          hpos.congr (hk 23 rfl) (hk 24 rfl) (hk 25 rfl), e22',
          he.grp hs hb5 hpl (by rw [hg', gOf_given rfl]) (by rw [hg', gOf_given rfl]),
          by rw [e29]; exact hlt, by rw [e29]; exact hne, fun q hq ↦ ?_⟩
        rw [e29, grpMsk, cmpMsk_bit] at hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨hq16, hb⟩ := hq
        refine ⟨hq16, ?_⟩
        rw [he.grpByteV hs hb5 hpl hq16, byteV_dup 31 q hq16, hv, h31 _ (Nat.mod_lt _ (by decide))] at hb
        exact UInt8.toNat_inj.mp hb
    · simp only [μ, lvl, grpN, hk 23 rfl, e29]
      omega

end

end ProverX64V3Clmul.Shim.Start.Insert
