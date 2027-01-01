module

public import ProverAsm.Commit.X64.RebuildNext.Facts
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RebuildNext.Cuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext

/-!
# `Rebuild::new`'s iterator: the entry of `next`

`c0` holds at the entry (`c0_at`). From it the function returns `None` when the slice is empty (`NextNone`), else it
reaches `c12` (`c0_step`).
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (NewBlk RtOk rsp_sub bytes_of_usizeAt rtOk_entry eq64 and64 usize_leaf)
open ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext

set_option Elab.async false

@[expose] public section

sym_walk w0 := run code (jumpTable code) cuts c0.i c0.S

/-- The entry's ghosts. -/
def g0 [Kraken.Labels] (a : NextArgs) (m0 : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m0 80 j else (((fixA a).find? fun p => p.1 == j).map (·.2)).getD 0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData}

omit [Host] in
theorem g0_fix [Kraken.Labels] : ∀ p ∈ fixA a, g0 a m0 p.1 = p.2 := by
  intro p hp
  simp only [fixA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
theorem g0_fixed [Kraken.Labels] : Fixed m0 80 (g0 a m0) := by
  refine ⟨fun r => ?_, rfl, BitVec.sub_add_cancel _ _⟩
  have h : r.idx < 18 := by cases r <;> decide
  unfold g0
  rw [ite_eq_left h]
  exact fixedG_reg m0 80 r

/-- **`c0` holds at the entry.** -/
theorem c0_at (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c0 (Allocd rt σ0 m0 [] [] (fixA a)) (g0 a m0) ⟨m0, Host.addrOf k⟩
      (rtRel σ0.own) := by
  have hC := ctx hpre hS
  have hF : Fixed m0 80 (g0 a m0) := g0_fixed
  have hR : ∀ {i}, i < 8 → (c0.regions (g0 a m0))[i]? = (Rg a m0)[i]? := fun hi =>
    regions8 hpre hF g0_fix (by decide) hi
  have hlen : ∀ {r b n}, (c0.regions (g0 a m0))[r]? = some (b, n) → r < 8 := fun h => regions_lt (B := c0.toCut) h
  have hstd := std_cut hpre hS hF g0_fix (c := c0) (by decide)
  obtain ⟨hrt, hdf, hdi, hsi, hmo, u0, u1, u2, u3, u4, u5, -, un, ug, ug', ur, -⟩ := id hpre
  let env := c0.envAt k (g0 a m0) m0
  have hbase : ∀ {i b n}, i < 8 → (Rg a m0)[i]? = some (b, n) → env.base i = b := fun hi h =>
    Env.base_eq (show (c0.regions (g0 a m0))[_]? = _ from (hR hi).trans h)
  have hwf : env.WFRo := by
    refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
    · rcases hstd.cases (hlen h) h with ⟨-, rfl, rfl⟩ | ⟨-, -, h, -⟩
      · obtain ⟨hS0, hS1⟩ := hC.stack
        show (rspOf m0 - BitVec.ofNat 64 80).toNat + 88 ≤ 2 ^ 64
        rw [rsp_sub (by omega)]; omega
      · exact h
    · rcases hstd.cases (hlen h) h with ⟨-, rfl, rfl⟩ | ⟨-, -, -, h⟩
      · exact fun j hj => (frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2).1
      · exact fun j hj => (h j hj).1
    · have hr := hlen h
      have hro' : r ∉ [3, 5, 6, 7] := hro
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      exact rg_apart hpre hS (by omega) (hlen h') hne ((hR hr).symm.trans h) ((hR (hlen h')).symm.trans h')
  have hword : ∀ {r o v p n} {y : Sym}, env.base r = p → UsizeAt m0.dmem (off p o) v →
      y.eval env = BitVec.ofNat 64 v → n = 8 →
      ∀ i < n, m0.dmem.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (byteOf (y.eval env) i) := by
    intro r o v p n y hb hu hy hn i hi
    subst hn
    rw [hb, hy, ← addr_add]
    exact bytes_of_usizeAt hu i hi
  have hoff0 : ∀ p : BitVec 64, off p 0 = p := fun p => BitVec.add_zero _
  have hptr : ∀ {i b n}, i < 8 → (Rg a m0)[i]? = some (b, n) →
      (Sym.ptr i 0).eval env = BitVec.ofNat 64 b.toNat := fun hi h => by
    show env.base _ + BitVec.ofInt 64 0 = _
    rw [hbase hi h, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact BitVec.add_zero _
  refine ⟨rfl, hF, hwf, Cut2.match_of (fun p hp => ?_) (fun w hw i hi => ?_) (fun p hp => ?_)
    (fun p hp => (by cases hp)) (fun p hp => (by cases hp)) (fun p hp => (by cases hp)),
    Kept.toRel (Kept.refl _), SameOutside.refl _ _,
    fun r b n hr _ => ?_, fun r hr => (by cases hr), hdf.df, fun _ h => absurd h not_inRegions_nil, g0_fix, σ0,
    rtOk_entry hrt, rfl, fun b hb => by cases hb⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf m0 = env.base 0 + BitVec.ofInt 64 80
      rw [hbase (i := 0) (by decide) rfl]; exact (BitVec.sub_add_cancel _ _).symm
    · show m0.regs.get64 .rdi = env.base 1 + BitVec.ofInt 64 0
      rw [hbase (i := 1) (by decide) rfl]; exact hdi.trans (BitVec.add_zero _).symm
    · show m0.regs.get64 .rsi = env.base 2 + BitVec.ofInt 64 0
      rw [hbase (i := 2) (by decide) rfl]; exact hsi.trans (BitVec.add_zero _).symm
    all_goals exact (fixedG_reg m0 80 _).symm
  · simp only [c0, keepW, initW, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
    · show m0.dmem.get? (env.base 0 + BitVec.ofNat 64 (80 + i)) = some (byteOf (word m0.dmem (rspOf m0)) i)
      rw [hbase (i := 0) (by decide) rfl, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      refine get?_of_word (fun j hj => ?_) hi
      have := (frame_ok hC (frame_in hC (j := 80 + j) (by omega)).1 (frame_in hC (j := 80 + j) (by omega)).2).1
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · show m0.dmem.get? (env.base 3 + BitVec.ofNat 64 (0 + i)) = _
      rw [hbase (i := 3) (by decide) rfl, Nat.zero_add]
      exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hrt.2.2.2.2.1 mal_sym hi
    · exact hword (hbase (i := 2) (by decide) rfl) u2 (hptr (i := 5) (by decide) rfl) rfl i hi
    · exact hword (hbase (i := 2) (by decide) rfl) u3 (hptr (i := 4) (by decide) rfl) rfl i hi
    · exact hword (hbase (i := 2) (by decide) rfl) u4 (hptr (i := 6) (by decide) rfl) rfl i hi
    · exact hword (hbase (i := 2) (by decide) rfl) u5 (hptr (i := 7) (by decide) rfl) rfl i hi
    · exact hword (hbase (i := 5) (by decide) rfl) (by rw [hoff0]; exact ug) rfl rfl i hi
    · exact hword (hbase (i := 6) (by decide) rfl) (by rw [hoff0]; exact ug') rfl rfl i hi
    · exact hword (hbase (i := 7) (by decide) rfl) (by rw [hoff0]; exact ur) rfl rfl i hi
    · exact hword (hbase (i := 2) (by decide) rfl) (by rw [hoff0]; exact u0)
        (by show a.p = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) rfl i hi
    · exact hword (hbase (i := 2) (by decide) rfl) u1 rfl rfl i hi
    · exact hword (hbase (i := 4) (by decide) rfl) (by rw [hoff0]; exact un) rfl rfl i hi
  · simp only [c0, labsAt, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact hbase (i := 3) (by decide) rfl
  · intro i hi
    rcases hstd.cases (k := k) (d := m0) (hlen hr) hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, h⟩
    · exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    · exact (h i hi).not_out hC

/-! ## From the entry -/

/-- The ghosts `fixA` keep their values across an edge. -/
theorem fixA_kept {σ : List (Nat × Sym)} {env : Env} (hx : ∀ p ∈ fixA a, env.vars p.1 = p.2)
    (h : GhostsKept σ [] [18, 20, 23, 24, 25, 21, 22, 26, 27, 28] = true) : ∀ p ∈ fixA a, gOf σ env p.1 = p.2 :=
  fun p hp => (ghostsKept_gOf (js := (fixA a).map (·.1)) h (List.mem_map_of_mem hp)).trans (hx p hp)

/-- At `c12`: the slice is not empty. -/
def P12 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : NextArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Allocd rt σ0 m0 [] [] (fixA a) g d ∧ 0 < a.subs.length

omit [Host] in
/-- The slice's length, as a word. -/
theorem len_lt [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) : a.subs.length < 2 ^ 64 :=
  hpre.2.2.2.2.2.2.1.1

/-- **From the entry**: `None`, or `c12`. -/
theorem c0_step (hp : NativeRustcX64.Placed code k) (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) :
    Eventually (step1 Host.exe) (fun st =>
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NextPost rt S σ0 a m0 st.data) ∨
      ∃ g, At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c12 (P12 rt σ0 m0 a) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := c0_at (k := k) hpre hS
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hx := g0_fix (a := a) (m0 := m0)
  have hT : ∀ r b n, 8 ≤ r → (c0.regions (g0 a m0))[r]? = some (b, n) → ∃ i m, SrcBlk a i m b ∧ n = 8 * m :=
    fun r b n hr h => absurd (regions_lt (B := c0.toCut) h) (by show ¬r < 8; omega)
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0)).eval
      (c0.envAt k (g0 a m0) m0) = b → (b = true ↔ a.subs.length = 0) := fun b hb => by
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 a.subs.length) (BitVec.ofNat 64 a.subs.length))
      (BitVec.ofNat 64 0) = true ↔ _
    rw [eq64, and64, beq_iff_eq]
    have := len_lt hpre
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ‹_›] at this
      simpa using this
    · intro h; rw [h]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h0 : a.subs.length = 0 := (hz true hc.1).mp rfl
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 80), (1, 24, 32)]) (by decide +kernel)
    obtain ⟨hdf, -, -, σ, hrt, hlv, -⟩ := alloc_leaf hpre hS hA hA.p hx (by decide) hT hm
      (lim := [(0, 0, 80), (1, 24, 32)]) (by decide +kernel) (by decide +kernel) hx
    have hrt0 := rtOk_leaf hC hA (std_cut hpre hS hA.fixed hx (by decide)) hm
      (lim := [(0, 0, 80), (1, 24, 32)]) (by decide +kernel) (by decide +kernel) (rtOk_entry hpre.1)
      (fun r hr b n h => by obtain ⟨i, m, h, -⟩ := hT r b n hr h; exact absurd h.2.1 (by have := h.1; omega))
    have hr1 : (c0.envAt k (g0 a m0) m0).regions[1]? = some (a.out, 48) :=
      regions8 hpre hA.fixed hx (by decide) (i := 1) (by decide)
    have hno : NoWrap a.out 48 := hA.wf.noWrap 1 _ _ hr1
    unfold NoWrap at hno
    refine .done _ (.inl ⟨e1, e2, hdf, hrt0.hole, .inl ⟨List.eq_nil_of_length_eq_zero h0,
      ⟨⟨rtPost_saved e3 fun _ h => h, hrt0.rtAt.1, hrt0.rtAt.2.1, ?_, fun x h => .inl h, hrt0.rtAt.2.2,
        hrt0.threads⟩, ?_⟩⟩⟩)
    · refine e4.mono fun x h => ?_
      rcases h with h | h | h | h
      · rcases inLim_append.mp (show InLim _ (([] ++ [(0, 0, 80)]) ++ [(1, 24, 32)]) x from h) with h | h
        · rcases dirt hpre hS hA hx (by decide) (lim := [(0, 0, 80)]) (by decide) h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ‹InLim _ ([] ++ [(0, 0, 80)]) x›
            simp only [List.nil_append, List.mem_singleton] at hq
            subst hq
            rw [show (c0.envAt k (g0 a m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 80, 88) from
              regions8 hpre hA.fixed hx (by decide) (i := 0) (by decide)] at hb
            cases hb
            rw [rsp_sub (by omega)] at h1 h2
            dsimp only at h1 h2
            refine .inr (.inl ?_)
            unfold scratch
            rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
            omega
          · exact .inr (.inr (.inr h))
        · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
          simp only [List.mem_singleton] at hq
          subst hq
          rw [hr1] at hb
          cases hb
          have ho : (a.out + BitVec.ofNat 64 24).toNat = a.out.toNat + 24 := toNat_add_ofNat _ _ (by omega)
          refine .inr (.inr (.inl ?_))
          unfold off
          rw [inRange_iff (by rw [ho]; omega), ho]
          dsimp only at h1 h2
          omega
      · exact h.elim .inl fun h => .inr (.inr (.inr h))
      · exact (out_scratch hC h).elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => absurd h not_inRegions_nil
      · exact .inr (.inr (.inr h))
    · exact usize_leaf (off := 24) (v := .lit 18446744073709551615) hm hr1 (by decide) (by decide +kernel)
  · have h0 : a.subs.length ≠ 0 := fun h => absurd ((hz false hc.1).mpr h) (by decide)
    have hx' : ∀ p ∈ fixA a, gOf [] (c0.envAt k (g0 a m0) m0) p.1 = p.2 := fixA_kept hx (by decide)
    have hP := alloc_leaf (fix' := fixA a) hpre hS hA hA.p hx (by decide) hT hm (lim := [(0, 0, 80)])
      (by decide +kernel) (by decide +kernel) hx'
    have hr8 : (c12.regions (gOf [] (c0.envAt k (g0 a m0) m0)))[8]? = some (a.p, 8) := rfl
    refine .done _ (.inr ⟨_, hA.next (B := c12) hm hpc (σ := []) (p := 8) (lim := [(0, 0, 80)]) (by decide +kernel)
      (fresh_tail hpre hS (base_of hpre hA.fixed) hx' (by decide) (by decide)
        (hA.kept.trans (hm.kept_ro hA.wf)) fun r b n hr h => ?_) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun x h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hP, by omega⟩⟩)
    · obtain rfl : r = 8 := by have := regions_lt (B := c12.toCut) h; change r < 9 at this; omega
      rw [hr8] at h
      cases h
      exact .inl ⟨by decide, by decide, 0, 1, ⟨by decide, by omega, (BitVec.add_zero _).symm⟩, rfl⟩
    · simp only [c12, List.mem_singleton] at hq
      subst hq
      show a.p = (c12.envAt k (gOf [] (c0.envAt k (g0 a m0) m0)) st'.data).base 8 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (c12.envAt k (gOf [] (c0.envAt k (g0 a m0) m0)) st'.data).regions[8]? = _ from hr8)]
      exact (BitVec.add_zero _).symm

end

end

end ProverAsm.Commit.X64.RebuildNext
