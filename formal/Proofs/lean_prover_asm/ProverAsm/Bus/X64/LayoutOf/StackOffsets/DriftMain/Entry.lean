module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Inv
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Vec

/-!
# `driftsort_main`: the entry

The entry cut (`entryGot 4160 [] ["malloc", "free"]`) holds at the entry (`entry_at`). From it
(`entry_step`): up to 512 words of scratch, the frame's, to `ds`; above, to `ma`; or
`capacity_overflow`, a stop.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (ult64)
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The entry's edge to `ds`: the scratch's words, the frame's 512 words at its offset 16. -/
def σS : List (Nat × Sym) := [(20, rS), (21, .lit 512), (23, .ptr 0 16)]

/-- The entry's edge to `ma`: the scratch's words, the words allocated and their bytes. -/
def σM : List (Nat × Sym) := [(20, rS), (21, kS), (22, .bin .mul .W64 kS (.lit 8))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {sizes xs : List Nat}
  {sp c : BitVec 64} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 4160 (gotLabs syms)

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 4160 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 4160 r

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

theorem g0_19 : g0 m0 19 = gotAddr "free" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

/-- The entry's regions: the frame, the GOT slots. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 4160, 4168), (gotAddr "malloc", 8), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 4168), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  rw [g0_17, g0_18, g0_19]

omit [Host] in
theorem syms_sub : syms.Sublist runtimeSyms := by decide

/-- The GOT slots of `malloc` and `free`. -/
theorem pre_got (hpre : Pre rt S σ0 sizes xs sp c m0) :
    GotAt m0 S ([(c, 16), (reg m0 .rdi, 8 * xs.length), (sp, 8 * sizes.length),
      (reg m0 .rdx, 8)].filter fun r => 0 < r.2) syms :=
  (gotAt_of_regions (pre_rt hpre) (pre_regions hpre) syms_sub).1

/-- **At the entry.** -/
theorem entry_at (hpre : Pre rt S σ0 sizes xs sp c m0) (hS : 4160 ≤ S) :
    At2 k m0 4160 (Out σ0 S m0) Hp entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hgot := pre_got hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4160) (by omega)
  have hfr : ∀ i < 4168, (rspOf m0 - BitVec.ofNat 64 4160 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 4160 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  have hfo := fun i (hi : i < 4168) => frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 4160 +
    BitVec.ofNat 64 i) (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)
  have hmal : "malloc" ∈ syms := by decide
  have hfree : "free" ∈ syms := by decide
  have hgm := fun {l} (hl : l ∈ syms) {i} (hi : i < 8) => got_mine hpre (syms_sub.subset hl) (i := i) hi
  have hfg : ∀ {l}, l ∈ syms → Apart (rspOf m0 - BitVec.ofNat 64 4160) 4168 (gotAddr l) 8 :=
    fun hl => StackOffsets.apart_of_disj (P := fun a => scratchRet m0 S a) (Q := Mine σ0 S m0)
      (by decide) (by decide) (fun i hi => frame_stack hpre hS (by rw [hfr i hi]; omega)
        (by rw [hfr i hi]; omega)) (fun i hi => hgm hl hi) fun a h1 h2 => h2.2.2.1 h1
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_
    · rw [entry_regions] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · unfold NoWrap; rw [hF]; omega
      · exact (hgot.1 _ hmal).2.1
      · exact (hgot.1 _ hfree).2.1
    · rw [entry_regions] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun i hi => (hfo i hi).1
      · exact GotAt.mapped hgot hmal
      · exact GotAt.mapped hgot hfree
    · rw [entry_regions]
      have hmf : Apart (gotAddr "malloc") 8 (gotAddr "free") 8 := by
        have := hgot.2; simp only [syms, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq] at this
        exact this.1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hfg hmal, hfg hfree⟩, hmf⟩
  refine At2.entry2 hwf
    (entryGot_words (rest := []) (syms := syms) (ret := 34) (fun _ hl _ hi => hgot.byte hl hi))
    (fun r b n hr i hi => ?_) hpre.1.2.2.2.2.2.2.2
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hfo i hi).2.2
  | 1, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hgm hmal hi).not_out hpre
  | 2, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hgm hfree hi).not_out hpre

/-- The slice's length, below `2^61`. -/
theorem len61 (hpre : Pre rt S σ0 sizes xs sp c m0) : xs.length < 2 ^ 61 := by
  have := hpre.2.2.2.2; omega

/-- **From the entry**: up to 512 words of scratch to `ds`, above to `ma`, or a stop. -/
theorem entry_step (hp : Placed code k) (hS : 4160 ≤ S) (hpre : Pre rt S σ0 sizes xs sp c m0) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 4160 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st) ∨
      (∃ g, At2 k m0 4160 (Out σ0 S m0) Hp ma (PMa rt σ0 m0 xs) g st) ∨ AtStop st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hdf : m0.df = false := hpre.1.2.2.2.2.2.2.2
  have hrt0 := pre_rt hpre
  have hrtA : RtAt rt σ0 m0 σ0 m0 := ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1, rfl, rfl⟩, fun a h => .inl h⟩
  have hn : (g0 m0 4).toNat = xs.length := by
    rw [show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg]; exact pre_n hpre
  have hn61 := len61 hpre
  have hr : (rS.eval (entry.envAt k (g0 m0) m0)).toNat = rN xs.length := by rw [rS_eval]; exact congrArg rN hn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, _, hpc⟩ => .done _ (.inr (.inr ⟨_, by simp [stopEntries], hpc.1⟩)), trivial⟩
  · -- up to 512 words: the frame's
    have hc1 : (rS.eval (entry.envAt k (g0 m0) m0)).toNat < 513 := by
      have h : SBool.eval (entry.envAt k (g0 m0) m0) (.cmp .ult .W64 rS (.lit 513)) = true := hc.1
      simpa [SBool.eval, Sym.eval, ult64] using h
    refine .done _ (.inl ⟨_, hA.next (B := ds) hm hpc (σ := σS) (p := 3) (lim := [(0, 0, 4160)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨(Coarsen.df_leaf hm).trans hdf, hk_leaf (HoleKept.refl m0) hm hA.wf rfl, hr,
        v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) rfl hpre.1.2.1,
        σ0, rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrtA,
        .inl ⟨by omega, ?_, rfl, rfl⟩⟩⟩)
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 16 = g0 m0 17 + BitVec.ofNat 64 16
    rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 4168) rfl]
    rfl
  · -- above: `malloc`
    have hc1 : 513 ≤ (rS.eval (entry.envAt k (g0 m0) m0)).toNat := by
      have h : SBool.eval (entry.envAt k (g0 m0) m0) (.cmp .ult .W64 rS (.lit 513)) = false := hc.2.1
      simpa [SBool.eval, Sym.eval, ult64] using h
    have hk : (kS.eval (entry.envAt k (g0 m0) m0)).toNat = rN xs.length := by
      rw [kS_eval, show (entry.envAt k (g0 m0) m0).vars 4 = g0 m0 4 from rfl, hn]; omega
    have hle := rN_le xs.length
    refine .done _ (.inr (.inl ⟨_, hA.next (B := ma) hm hpc (σ := σM) (p := 3) (lim := [(0, 0, 4160)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨(Coarsen.df_leaf hm).trans hdf, hk_leaf (HoleKept.refl m0) hm hA.wf rfl, hr, by omega, hk, ?_,
        v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) rfl hpre.1.2.1,
        rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4160)]) (by decide +kernel) (by decide) hrtA⟩⟩))
    show (BinOp.apply .mul .W64 (kS.eval (entry.envAt k (g0 m0) m0)) (BitVec.ofNat 64 8)).toNat = _
    rw [StackOffsets.mul8, StackOffsets.mul8_toNat (by omega), hk]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain
