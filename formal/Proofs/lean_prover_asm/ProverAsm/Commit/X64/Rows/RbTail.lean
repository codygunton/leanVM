module

public import ProverAsm.Commit.X64.Rows.RbBrLink
public import ProverAsm.Commit.X64.Rows.RbTailCuts
public meta import ProverAsm.Commit.X64.Rows.RbTailCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the tail (2161 to the return)

`frees4`: the parts, the places, the rows built and the sub-blocks are freed, and the result is written. `end4`: the pops
and the return.
-/

namespace ProverAsm.Commit.X64.Rows.Tag2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)

set_option Elab.async false

@[expose] public section

/-- The blocks that the tail frees. -/
abbrev tlL (pt pl bt sb : BitVec 64) (cap cnt tot : Nat) : List (BitVec 64 × Nat) :=
  [(pt, 48 * cap), (pl, 8 * cnt), (bt, 8 * tot), (sb, 8 * cnt)]

/-- The ghosts of the tail. -/
structure TlG (g1 : Nat → BitVec 64) (pt pl bt sb : BitVec 64) (cnt tot : Nat) : Prop where
  g41 : g1 41 = pt
  g24 : g1 24 = pl
  g71 : g1 71 = bt
  g70 : g1 70 = sb
  g72 : g1 72 = BitVec.ofNat 64 tot
  g55 : g1 55 = BitVec.ofNat 64 cnt
  g54 : low .W8 (g1 54) = 0

/-- What stays true through the tail. -/
structure TlS [Kraken.Labels] (rt : Runtime) (σv : RtState) (m : MachineData) (g1 : Nat → BitVec 64)
    (l : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  same : ∀ j < 73, g j = g1 j
  rt : ∃ σ, RtOk rt σv m σ d ∧ σ.live = l

end

public section

sym_walk wT0 := run code jtT cutsT t0.i t0.S
sym_walk wT1 := run code jtT cutsT t1.i t1.S
sym_walk wT2 := run code jtT cutsT t2.i t2.S
sym_walk wT3 := run code jtT cutsT t3.i t3.S
sym_walk wT4 := run code jtT cutsT t4.i t4.S

/-- The flag's low byte is 0. -/
theorem flag_and [Kraken.Labels] {env : Env} (h : low .W8 (env.vars 54) = 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 54) (.var 54)) (.lit 0)).eval env = true := by
  show (low .W8 (BinOp.apply .and .W8 (env.vars 54) (env.vars 54)) == low .W8 (BitVec.ofNat 64 0)) = true
  simp only [BinOp.apply, h]
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σv σ : RtState} {m : MachineData} {ps : List Nat} {len : Nat}
  {c : Cut2} {g g1 : Nat → BitVec 64} {st : MachineState} {pt pl bt sb : BitVec 64} {cap tot : Nat}
  {l : List (BitVec 64 × Nat)}

theorem TlS.got (h : TlS rt σv m g1 l g st.data) (hG : GotG m g1) : GotG m g :=
  ⟨(h.same 18 (by decide)).trans hG.g18, (h.same 19 (by decide)).trans hG.g19,
    (h.same 20 (by decide)).trans hG.g20, (h.same 57 (by decide)).trans hG.g57⟩

/-- **The frees of the tail.** -/
theorem frees4 (h : FreePre rt S σv σ m ps len (tlL pt pl bt sb cap ps.length tot)) (hp : Placed code k)
    (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S) (hG : GotG m g1) (hT : TlG g1 pt pl bt sb ps.length tot)
    (hc0 : 0 < ps.length) (hc1 : ps.length < 2 ^ 64) (ht0 : 0 < tot) (ht1 : tot < 2 ^ 64)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t0 (TlS rt σv m g1 σ.live) g st (rtRel σv.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t4
      (TlS rt σv m g1 ((tlL pt pl bt sb cap ps.length tot).foldl List.erase σ.live)) g' st' (rtRel σv.own)) st := by
  have hnd := h.nodup
  simp only [tlL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -, -⟩ := hnd
  have nz : ∀ {v : Nat}, 0 < v → v < 2 ^ 64 → BitVec.ofNat 64 v ≠ 0 := fun h0 h1 he => by
    have he := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, show (0 : BitVec 64).toNat = 0 from rfl] at he
    omega
  have mem := fun b (hb : b ∈ tlL pt pl bt sb cap ps.length tot) => h.live b hb
  have b1 : (pt, 48 * cap) ∈ tlL pt pl bt sb cap ps.length tot := by simp
  have b2 : (pl, 8 * ps.length) ∈ tlL pt pl bt sb cap ps.length tot := by simp
  have b3 : (bt, 8 * tot) ∈ tlL pt pl bt sb cap ps.length tot := by simp
  have b4 : (sb, 8 * ps.length) ∈ tlL pt pl bt sb cap ps.length tot := by simp
  -- the parts
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  refine Eventually.bind (p := fun st1 => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t1
    (TlS rt σv m g1 (σ.live.erase (pt, 48 * cap))) g' st1 (rtRel σv.own)) ?_ ?_
  · refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wT0 ⟨trivial, rfl, trivial⟩ ?_
    refine ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · have hc : (!(SBool.cmp .eq .W8 (.bin .and .W8 (.var 54) (.var 54)) (.lit 0)).eval (t0.envAt k g st.data)) = true :=
        hc.1
      rw [flag_and (env := t0.envAt k g st.data) (by
        show low .W8 (g 54) = 0; rw [hF.same 54 (by decide)]; exact hT.g54)] at hc
      cases hc
    · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hF.df hrt (p := pt) (n := 48 * cap)
        (by rw [hl]; exact mem _ (by simp)) (h.own _ b1) hm hpc (B := t1) rfl rfl
        ((hm.regs .rdi (.var 41) rfl).trans ((hF.same 41 (by decide)).trans hT.g41)) (σs := [])
        (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
        fun d2 σ' hdf2 hrt2 hl2 => ⟨hdf2, hF.same, σ', hrt2, by rw [hl2, hl]⟩
  rintro st1 ⟨g2, hA⟩
  -- the places
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  refine Eventually.bind (p := fun st1 => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t2
    (TlS rt σv m g1 ((σ.live.erase (pt, 48 * cap)).erase (pl, 8 * ps.length))) g' st1 (rtRel σv.own)) ?_ ?_
  · refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wT1 ⟨trivial, rfl, trivial⟩ ?_
    refine ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · exact absurd (((hF.same 55 (by decide)).trans hT.g55).symm.trans ((zero_test (.var 55) hc.1).mp rfl)) (nz hc0 hc1)
    · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hF.df hrt (p := pl) (n := 8 * ps.length)
        (by rw [hl]; exact (List.mem_erase_of_ne fun h => n1 h.symm).mpr (mem _ (by simp))) (h.own _ b2) hm hpc
        (B := t2) rfl rfl
        ((hm.regs .rdi (.var 24) rfl).trans ((hF.same 24 (by decide)).trans hT.g24)) (σs := [])
        (lim := [(0, 0, 608), (1, 0, 24)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
        fun d2 σ' hdf2 hrt2 hl2 => ⟨hdf2, hF.same, σ', hrt2, by rw [hl2, hl]⟩
  rintro st2 ⟨g3, hA⟩
  -- the rows built
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  refine Eventually.bind (p := fun st1 => ∃ g', At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t3
    (TlS rt σv m g1 (((σ.live.erase (pt, 48 * cap)).erase (pl, 8 * ps.length)).erase (bt, 8 * tot))) g' st1
      (rtRel σv.own)) ?_ ?_
  · refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wT2 ⟨trivial, rfl, trivial⟩ ?_
    refine ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · exact absurd (((hF.same 72 (by decide)).trans hT.g72).symm.trans (eq0.mp hc.1)) (nz ht0 ht1)
    · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hF.df hrt (p := bt) (n := 8 * tot)
        (by rw [hl]; exact (List.mem_erase_of_ne fun h => n4 h.symm).mpr ((List.mem_erase_of_ne fun h => n2 h.symm).mpr
          (mem _ (by simp)))) (h.own _ b3) hm hpc (B := t3) rfl rfl
        ((hm.regs .rdi (.var 71) rfl).trans ((hF.same 71 (by decide)).trans hT.g71)) (σs := [])
        (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
        fun d2 σ' hdf2 hrt2 hl2 => ⟨hdf2, hF.same, σ', hrt2, by rw [hl2, hl]⟩
  rintro st3 ⟨g4, hA⟩
  -- the sub-blocks
  have hF := hA.p
  have hstd := free_std h (ex := []) rfl (hF.got hG) hA fun i b z hb => by simp at hb
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wT3 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact absurd (((hF.same 55 (by decide)).trans hT.g55).symm.trans ((zero_test (.var 55) hc.1).mp rfl)) (nz hc0 hc1)
  · exact free_held h.ctx h.al hSr hfree hA hstd (no_reg (by decide)) hF.df hrt (p := sb) (n := 8 * ps.length)
      (by rw [hl]; exact (List.mem_erase_of_ne fun h => n6 h.symm).mpr ((List.mem_erase_of_ne fun h => n5 h.symm).mpr
        ((List.mem_erase_of_ne fun h => n3 h.symm).mpr (mem _ (by simp))))) (h.own _ b4) hm hpc (B := t4) rfl rfl
      ((hm.regs .rdi (.var 70) rfl).trans ((hF.same 70 (by decide)).trans hT.g70)) (σs := [])
      (lim := [(0, 0, 608)]) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
      fun d2 σ' hdf2 hrt2 hl2 => ⟨hdf2, hF.same, σ', hrt2, by rw [hl2, hl]; rfl⟩

/-- **The pops and the return.** -/
theorem end4 {bl : List (BitVec 64 × Nat)} (h : FreePre rt S σv σ m ps len bl) (hp : Placed code k) (hG : GotG m g1)
    {out : BitVec 64} {n : Nat} (h38 : g1 38 = BitVec.ofNat 64 n) (h40 : g1 40 = out) (hn : n < 2 ^ 64)
    (hA : At2 k m 608 (Out 608 [] σv S m) (Hp σv m) t4 (TlS rt σv m g1 l) g st (rtRel σv.own)) :
    Eventually (step1 Host.exe) (TailRet rt S σv m out n l) st := by
  have hC := h.ctx
  have hF := hA.p
  have hg := hF.got hG
  obtain ⟨σ1, hrt, hl⟩ := hF.rt
  have hstd := free_std h (ex := []) rfl hg hA fun i b z hb => by simp at hb
  refine At2.walk hp hA (cuts := cutsT) (jt := jtT) wT4 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hex : exitOk 608 t4.toCut wT4.S0 (.var 16) [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
  have hw : writesWithin wT4.S0 [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  have h5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  have hr1 : (t4.envAt k g st.data).regions[1]? = some (reg m .rdi, 24) := by
    rw [← h5]; rfl
  have hto : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have w0 := known_usize hA hm (r := 1) (o := 0) (v := .var 38) (by decide) hr1 (by decide) (by decide +kernel)
  have w8 := known_usize hA hm (r := 1) (o := 8) (v := .var 40) (by decide) hr1 (by decide) (by decide +kernel)
  have w16 := known_usize hA hm (r := 1) (o := 16) (v := .var 38) (by decide) hr1 (by decide) (by decide +kernel)
  rw [show (Sym.var 38).eval (t4.envAt k g st.data) = g 38 from rfl, hF.same 38 (by decide), h38, hto] at w0 w16
  rw [show (Sym.var 40).eval (t4.envAt k g st.data) = g 40 from rfl, hF.same 40 (by decide), h40] at w8
  rw [BitVec.add_zero] at w0
  refine .done _ ⟨e1, e2, e3, (df_leaf hm).trans hF.df,
    exit_frame (R := InRange (reg m .rdi) 24) hC hA hstd (fun r hr b z hb j hj => ?_)
      (lim := [(0, 0, 608), (1, 0, 24)]) (by decide +kernel) e4, w0, w8, w16, σ1,
    rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt fun r hr b z h => ?_, hl⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [show (t4.regions g)[1]? = some (reg m .rdi, 24) from hr1] at hb
    cases hb
    exact inRange_lt hj
  · rw [show (t4.envAt k g st.data).regions[r]? = none from no_reg (by decide) r hr] at h
    cases h

end

#guard_axioms frees4
#guard_axioms end4

end

end ProverAsm.Commit.X64.Rows.Tag2
