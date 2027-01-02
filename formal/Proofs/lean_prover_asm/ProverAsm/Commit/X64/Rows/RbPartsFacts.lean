module

public import ProverAsm.Commit.X64.Rows.PartsGrow
public import ProverAsm.Commit.X64.Rows.RbPlacesEntry
public import ProverAsm.Commit.X64.Rows.RbPartsCuts
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the facts of the output and the parts

`PartsFacts` with the ghosts of tag 2.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- A register's low byte after a `setcc` of a false condition. -/
theorem flag_low (x : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x 0) = 0 := by
  have h : BitVec.setWidth 8 (x.replaceLow (0 : BitVec 8)) = 0 := setWidth_replaceLow x 0
  exact h

/-- The size test of the output: both parts of it are false below `2 ^ 63` bytes. -/
theorem size_fits2 [Kraken.Labels] {env : Env} {a y z : Sym} {s : Nat} (ha : a.eval env = BitVec.ofNat 64 s)
    (hs : 8 * s < 2 ^ 63)
    (h : (SBool.cmp .eq .W8 (.bin .or .W8
      (.bin .merge .W8 y (.ite (.and
        (SBool.not (.cmp .ult .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))
        (SBool.not (.cmp .eq .W64 (.bin .mul .W64 a (.lit 8)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 z (.ite (.and (SBool.not (.cmp .ult .W64 a (.lit 2305843009213693951)))
        (SBool.not (.cmp .eq .W64 a (.lit 2305843009213693951)))) (.lit 1) (.lit 0))))
      (.lit 0)).eval env = false) : False := by
  have h2 : (_ || _) = true := size_le ha hs
  have h4 : ((SBool.cmp .ult .W64 a (.lit 2305843009213693951)).eval env ||
      (SBool.cmp .eq .W64 a (.lit 2305843009213693951)).eval env) = true := by
    rw [ult_ev (n := 2305843009213693951) ha rfl (by omega) (by decide), Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (by omega)
  have h3 : ∀ b c : Bool, (b || c) = true → (!b && !c) = false := by decide
  have key : ∀ y z : BitVec 64, CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 y (BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 z (BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = true := fun y z => by
    simp only [CmpOp.apply, BinOp.apply, low, ext, beq_iff_eq]
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    have hi : i < 8 := hi
    have h0 : ∀ {n : Nat} (x : BitVec n), (BitVec.append x (0#8)).getLsbD i = false := fun x => by
      show (x ++ 0#8).getLsbD i = false
      simp [BitVec.getLsbD_append, hi]
    simp [hi, BitVec.replaceLow]
    exact ⟨h0 _, h0 _⟩
  exact Bool.noConfusion ((show ∀ (b c : Bool), b = false → c = false →
    (CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 (y.eval env) (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (z.eval env) (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
        (BitVec.ofNat 64 0)) = true by
      rintro _ _ rfl rfl; exact key _ _) _ _ (h3 _ _ h2) (h3 _ _ h4) |>.symm.trans h)

/-! ## The state -/

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep n : Nat} {σ0 : RtState} {lane : Nat → Array K}
  {ps : List Nat} {X : Old} {xs : List K} {w : BitVec 64} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {bs : List (BitVec 64 × Nat)}

/-- **After the places**: the captures' ghosts, the blocks `bs` and the places, all filled. -/
structure Arm (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N deep n : Nat) (X : Old) (ps : List Nat)
    (bs : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  fix : ∀ p ∈ fixB N deep n X ps.length, g p.1 = p.2
  blks : Blks rt σ0 m0 (bs ++ [(g 24, 8 * ps.length)]) d
  low : Low ps (N - deep) (g 24) ps.length d.dmem

theorem Cap.arm {d : MachineData} (h : Cap rt σ0 m0 N deep n X ps ps.length g d) : Arm rt σ0 m0 N deep n X ps [] g d := by
  obtain ⟨hdf, f, ⟨h0, h8, σ, hrt, hl, hnb⟩, hlow⟩ := h
  exact ⟨hdf, f, ⟨σ, hrt, hl, fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨h0, h8, hnb⟩⟩, hlow⟩

/-- **`Arm` after a leaf that writes no block**, at ghosts that agree on those it speaks of. -/
theorem Arm.leaf (h : Arm rt σ0 m0 N deep n X ps bs g st.data) (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {M : Nat}
    (hstd : StdCut 608 M [1] [] σ0 S m0 c g) (hno : ∀ r, M ≤ r → (c.regions g)[r]? = none) {Sy : SState}
    {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk M [1] c lim = true) {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [21, 22, 23, 24, 25, 26, 36, 37, 70, 71, 72, 73], g' j = g j) : Arm rt σ0 m0 N deep n X ps bs g' st1.data ∧
      SameBlks (bs ++ [(g 24, 8 * ps.length)]) st.data.dmem st1.data.dmem := by
  have hs := h.blks.keep hC hA hstd hm hw hl hno
  have e : ∀ {j}, j ∈ [21, 22, 23, 24, 25, 26, 36, 37, 70, 71, 72, 73] → g' j = g j := fun hj => hg _ hj
  refine ⟨⟨(df_leaf hm).trans h.df, fixB_of h.fix (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide))
    (e (by decide)) (e (by decide)) (e (by decide))
    (e (by decide)) (e (by decide)) (e (by decide)) (e (by decide)), ?_, ?_⟩, hs⟩
  · rw [e (by decide)]
    exact h.blks.leaf hC hA hstd hm hw hl fun r hr b z hb => by rw [hno r hr] at hb; cases hb
  · rw [e (by decide)]
    exact h.low.same hs

end

end

end ProverAsm.Commit.X64.Rows.Tag2

