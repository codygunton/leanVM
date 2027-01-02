module

public import ProverAsm.Bus.X64.VFold.Local
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: from the entry to the realignment

The walk through the prologue to `f` (`entry_step`): the local area and the return slot below it,
new on the stack, and the environment's seven objects, new read-only regions within the bytes the
task reads, their bases the environment's words.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jumpTargets cuts entry.i entry.S

/-- The realigned RSP less 8768: the local area's base. -/
def rspF : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551552)) (.lit 8768)

/-- The edge to `f`: the local area's base, the return slot's, the environment's words. -/
def σF : List (Nat × Sym) :=
  [(23, rspF), (24, .bin .sub .W64 rspF (.lit 8))] ++
    (List.range 7).map fun j => (envG j, .load 2 (8 * j) 8)

/-- A region apart from the stack: not wrapping, data memory at the entry. -/
def OffS (S : Nat) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  NoWrap b n ∧ Mapped m0.dmem b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The entry's read-only regions are apart from the stack. -/
theorem ro_off (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {b : BitVec 64} {n : Nat}
    (hx : (b, n) ∈ [(reg m0 .rsi, 56), (gotAddr "memcpy", 8), (gotAddr "memset", 8),
        ((Kraken.label! ".LCPI400_0").toBitVec, 8), ((Kraken.label! ".LCPI400_1").toBitVec, 32),
        ((Kraken.label! oneL).toBitVec, 24)]) : OffS S m0 b n := by
  obtain ⟨hnw, hm, -⟩ := ro_facts hpre hS hx
  refine ⟨hnw, hm, ?_⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨-, -, hw⟩ := envblk_facts hpre
    exact (within_off hpre hS hw hnw (by decide)).1
  · exact (got_facts hpre (l := "memcpy") (by simp)).2.2.1
  · exact (got_facts hpre (l := "memset") (by simp)).2.2.1
  · exact (const_facts hpre (t := (".LCPI400_0", wordsLE [1])) (by simp [consts])).2.2.2.1
  · exact (const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles)) (by simp [consts])).2.2.2.1
  · exact (const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])).2.2.2.1

/-- The environment's objects are apart from the stack and from the result. -/
theorem env_off (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {j : Nat} (hj : j < 7) :
    OffS S m0 (envW m0 j) envSz[j]! ∧ Apart (envW m0 j) envSz[j]! (reg m0 .rdi) 288 := by
  obtain ⟨hnw, hm, hw⟩ := env_objs hpre hj
  have hpos : 0 < envSz[j]! := by interval_cases j <;> decide
  obtain ⟨h1, h2, -⟩ := within_off hpre hS hw hnw hpos
  exact ⟨⟨hnw, hm, h1⟩, h2 _ (List.mem_cons_self ..) (res_facts hpre).1 (show 0 < 288 by decide)⟩

/-- **From the entry to the realignment.** -/
theorem entry_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) :
    Eventually C.tr
      (fun st => ∃ g, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f (Penv S inputs dst i m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (H := Hv inputs dst i m0) hpre (by omega)
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  refine At2.walkWr hp hA (wIn_of (l := [(17, 56), (5, 288)]) (by decide) fun p h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact wIn_frame (outs := outs inputs dst i m0) hA.fixed (show 48 ≤ S by omega)
    · show ∀ j < 288, C.Wr (g0 m0 5 + BitVec.ofNat 64 j)
      rw [show g0 m0 5 = reg m0 .rdi from hA.fixed.regs .rdi]
      exact wIn_out (m0 := m0) (S := S) (outs := outs inputs dst i m0) List.mem_cons_self) (cuts := cuts) (jt := jumpTargets) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hr := entry_regions (k := k) (m0 := m0) (d := m0)
  have hb0 : env.base 0 = rspOf m0 - BitVec.ofNat 64 48 := by
    show ((env.regions[0]?).map (·.1)).getD 0 = _; rw [hr]; rfl
  have hb2 : env.base 2 = reg m0 .rsi := by
    show ((env.regions[2]?).map (·.1)).getD 0 = _; rw [hr]; rfl
  obtain ⟨hbnw, hbm, -⟩ := envblk_facts hpre
  have hbap := (ro_facts hpre (by omega) (b := reg m0 .rsi) (n := 56) (by simp)).2.2.1
  -- the environment's words
  have hlw : ∀ j < 7, env.load 2 (8 * j) 8 = envW m0 j := fun j hj => by
    rw [ProverAsm.Bus.X64.LayoutTables.load_word (fun t ht => by
      rw [hb2, addr_add]; exact hbm _ (by omega)), hb2]
    rfl
  have hgl : ∀ j < 7, gOf σF env (envG j) = env.load 2 (8 * j) 8 := fun j hj => by
    interval_cases j <;> rfl
  have genv : ∀ j < 7, gOf σF env (envG j) = envW m0 j := fun j hj => (hgl j hj).trans (hlw j hj)
  -- the local area
  have hl : rspF.eval env = ((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 8768 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 8768) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bsub, hb0]
    simp [BinOp.apply, low, ext]
  have hlok := locOk_realign hpre hS
  rw [← hl] at hlok
  obtain ⟨l, hl_def⟩ : ∃ l, rspF.eval env = l := ⟨_, rfl⟩
  rw [hl_def] at hlok
  have g23 : gOf σF env 23 = l := hl_def
  have g24 : gOf σF env 24 = l - BitVec.ofNat 64 8 := by
    show BinOp.apply .sub .W64 (rspF.eval env) (BitVec.ofNat 64 8) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bsub, hl_def]
  have glow : ∀ j < 23, gOf σF env j = g0 m0 j := fun j hj => by
    interval_cases j <;> rfl
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hlok
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  -- the regions at `f`
  have hreg : f.regions (gOf σF env) =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 288), (reg m0 .rsi, 56),
        (gotAddr "memcpy", 8), (gotAddr "memset", 8), ((Kraken.label! ".LCPI400_0").toBitVec, 8),
        ((Kraken.label! ".LCPI400_1").toBitVec, 32), ((Kraken.label! oneL).toBitVec, 24), (l, 8768),
        (l - BitVec.ofNat 64 8, 8), (envW m0 0, 24), (envW m0 1, 80), (envW m0 2, 24), (envW m0 3, 72),
        (envW m0 4, 120), (envW m0 5, 192), (envW m0 6, 24)] := by
    have e17 : gOf σF env 17 = rspOf m0 - BitVec.ofNat 64 48 := (glow 17 (by omega)).trans g0_17
    have e5 : gOf σF env 5 = reg m0 .rdi := (glow 5 (by omega)).trans (g0_reg .rdi)
    have e4 : gOf σF env 4 = reg m0 .rsi := (glow 4 (by omega)).trans (g0_reg .rsi)
    have e18 : gOf σF env 18 = gotAddr "memcpy" := (glow 18 (by omega)).trans (g0_lab (j := 0) (by decide))
    have e19 : gOf σF env 19 = gotAddr "memset" := (glow 19 (by omega)).trans (g0_lab (j := 1) (by decide))
    have e20 : gOf σF env 20 = (Kraken.label! ".LCPI400_0").toBitVec :=
      (glow 20 (by omega)).trans (g0_lab (j := 2) (by decide))
    have e21 : gOf σF env 21 = (Kraken.label! ".LCPI400_1").toBitVec :=
      (glow 21 (by omega)).trans (g0_lab (j := 3) (by decide))
    have e22 : gOf σF env 22 = (Kraken.label! oneL).toBitVec :=
      (glow 22 (by omega)).trans (g0_lab (j := 4) (by decide))
    show [(gOf σF env 17, 56), (gOf σF env 5, 288), (gOf σF env 4, 56), (gOf σF env 18, 8),
      (gOf σF env 19, 8), (gOf σF env 20, 8), (gOf σF env 21, 32), (gOf σF env 22, 24),
      (gOf σF env 23, 8768), (gOf σF env 24, 8), (gOf σF env (envG 0), 24), (gOf σF env (envG 1), 80),
      (gOf σF env (envG 2), 24), (gOf σF env (envG 3), 72), (gOf σF env (envG 4), 120),
      (gOf σF env (envG 5), 192), (gOf σF env (envG 6), 24)] = _
    rw [e17, e5, e4, e18, e19, e20, e21, e22, g23, g24, genv 0 (by decide), genv 1 (by decide),
      genv 2 (by decide), genv 3 (by decide), genv 4 (by decide), genv 5 (by decide), genv 6 (by decide)]
  have hres := res_facts hpre
  have offRes : OffS S m0 (reg m0 .rdi) 288 := ⟨hres.1, hres.2.1, hres.2.2⟩
  have cls : ∀ r2 b2 n2, (f.regions (gOf σF env))[r2]? = some (b2, n2) →
      (r2 = 0 ∧ b2 = rspOf m0 - BitVec.ofNat 64 48 ∧ n2 = 56) ∨ (r2 = 8 ∧ l = b2 ∧ n2 = 8768) ∨
        (r2 = 9 ∧ l - BitVec.ofNat 64 8 = b2 ∧ n2 = 8) ∨ (r2 = 1 ∧ b2 = reg m0 .rdi ∧ n2 = 288) ∨
        (r2 ∈ f.ro ∧ OffS S m0 b2 n2 ∧ (10 ≤ r2 → Apart b2 n2 (reg m0 .rdi) 288)) := by
    intro r2 b2 n2 hb2
    rw [hreg] at hb2
    have ro2 := fun b n hx => ro_off (m0 := m0) hpre (by omega) (b := b) (n := n) hx
    have en := fun j hj => env_off (m0 := m0) hpre (by omega) (j := j) hj
    match r2, hb2 with
    | 0, hb2 => cases hb2; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hb2 => cases hb2; exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    | 2, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 3, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 4, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 5, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 6, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 7, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, ro2 _ _ (by simp), by omega⟩)))
    | 8, hb2 => cases hb2; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 9, hb2 => cases hb2; exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))
    | 10, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 0 (by decide)).1, fun _ => (en 0 (by decide)).2⟩)))
    | 11, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 1 (by decide)).1, fun _ => (en 1 (by decide)).2⟩)))
    | 12, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 2 (by decide)).1, fun _ => (en 2 (by decide)).2⟩)))
    | 13, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 3 (by decide)).1, fun _ => (en 3 (by decide)).2⟩)))
    | 14, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 4 (by decide)).1, fun _ => (en 4 (by decide)).2⟩)))
    | 15, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 5 (by decide)).1, fun _ => (en 5 (by decide)).2⟩)))
    | 16, hb2 => cases hb2; exact .inr (.inr (.inr (.inr ⟨by decide, (en 6 (by decide)).1, fun _ => (en 6 (by decide)).2⟩)))
  -- the frame's bytes and the local area are on the stack
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hsame : SameOutside m0.dmem st'.data.dmem (InLim env [(0, 0, 48)]) :=
    hm.sameOutside_within hA.wf (by decide +kernel)
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 8) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ ?_ ?_ ?_ ⟨⟨?_, (hm.df).trans (pre_parts hpre).1, g23 ▸ hlok, by rw [g23, g24]⟩,
      fun j hj => genv j hj⟩⟩
  · -- the new regions: the local area, the return slot, the environment's objects
    intro r hr b n hb
    rcases cls r b n hb with ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨hro, ho, hre⟩
    · omega
    · obtain ⟨h1, h2, h3, h4⟩ := stack_fresh hpre (by omega) hk (b := l) (n := 8768) (by omega) (by omega)
      refine ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h, fun _ j hj => .inl (h4 j hj)⟩
      rcases cls r2 b2 n2 hb2 with ⟨-, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, ho2, -⟩
      · exact h3
      · exact absurd rfl hne
      · unfold Apart; rw [l8]; omega
      · exact apart_on_stack hpre offRes.2.2 (by omega) (by omega)
      · exact apart_on_stack hpre ho2.2.2 (by omega) (by omega)
    · obtain ⟨h1, h2, h3, h4⟩ := stack_fresh hpre (by omega) hk (b := l - BitVec.ofNat 64 8) (n := 8)
        (by rw [l8]; omega) (by rw [l8]; omega)
      refine ⟨h1, h2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h, fun _ j hj => .inl (h4 j hj)⟩
      rcases cls r2 b2 n2 hb2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, ho2, -⟩
      · exact h3
      · unfold Apart; rw [l8]; omega
      · exact absurd rfl hne
      · exact apart_on_stack hpre offRes.2.2 (by rw [l8]; omega) (by rw [l8]; omega)
      · exact apart_on_stack hpre ho2.2.2 (by rw [l8]; omega) (by rw [l8]; omega)
    · omega
    · have hr10 : 10 ≤ r := by simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hro; omega
      refine ⟨fun j hj => hk _ (ho.2.1 j hj), ho.1, fun r2 b2 n2 hne hb2 hro2 => ?_,
        fun _ => (apart_frame hpre (by omega) ho.2.2 ho.1).2,
        fun h => absurd h (by simp only [f, List.mem_cons, List.not_mem_nil, or_false]; omega)⟩
      rcases hro2 with h | h
      · exact absurd hro h
      rcases cls r2 b2 n2 hb2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h2, -, -⟩
      · exact (apart_on_stack hpre ho.2.2 (by rw [h48]; omega) (by rw [h48]; omega)).symm
      · exact (apart_on_stack hpre ho.2.2 (by omega) (by omega)).symm
      · exact (apart_on_stack hpre ho.2.2 (by rw [l8]; omega) (by rw [l8]; omega)).symm
      · exact hre hr10
      · exact absurd h2 h
  · -- the aliases: the return slot 8 below the local area, the environment's words
    intro q hq
    have fb : ∀ r', (f.envAt k (gOf σF env) st'.data).base r' =
        (((f.regions (gOf σF env))[r']?).map (·.1)).getD 0 := fun _ => rfl
    rcases List.mem_cons.mp hq with rfl | hq
    · show gOf σF env 23 + BitVec.ofInt 64 (-8) = gOf σF env 24 + BitVec.ofInt 64 0
      rw [g23, g24, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      rw [List.mem_range] at hj
      have hb10 : (f.envAt k (gOf σF env) st'.data).base (10 + j) = envW m0 j := by
        rw [fb, hreg]; interval_cases j <;> rfl
      have hb2' : (f.envAt k (gOf σF env) st'.data).base 2 = reg m0 .rsi := by rw [fb, hreg]; rfl
      show (f.envAt k (gOf σF env) st'.data).load 2 (8 * j) 8 = _
      rw [hb10, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← hlw j hj]
      unfold Env.load
      rw [hb2', hb2]
      congr 2
      apply List.map_congr_left
      intro t ht
      rw [List.mem_range] at ht
      congr 1
      refine hsame _ fun ⟨q, hq, bq, sq, hbq, h1, h2⟩ => ?_
      rw [List.mem_singleton] at hq
      subst hq
      rw [hr] at hbq
      cases hbq
      unfold Apart at hbap
      unfold NoWrap at hbnw
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega), h48] at h1 h2
      rw [h48] at hbap
      omega
  · -- alignment: the local area, `.LCPI400_1`
    have b8 : (f.envAt k (gOf σF env) st'.data).base 8 = l := by
      show (((f.regions (gOf σF env))[8]?).map (·.1)).getD 0 = _; rw [hreg]; rfl
    have b6 : (f.envAt k (gOf σF env) st'.data).base 6 = (Kraken.label! ".LCPI400_1").toBitVec := by
      show (((f.regions (gOf σF env))[6]?).map (·.1)).getD 0 = _; rw [hreg]; rfl
    have htal := (const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles))
      (by simp [consts])).2.2.2.2.2
    dsimp only at htal
    rw [show tableAlign ".LCPI400_1" = 32 by decide] at htal
    intro q hq
    simp only [f, alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hal : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (f.envAt k (gOf σF env) st'.data).base r = b →
        b.toNat % 2 ^ n = 0 → n ≤ 6 →
        ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (f.envAt k (gOf σF env) st'.data)).toNat < 1 :=
      fun r b n hb hbn hn => by
        show (BinOp.apply .and .W64 ((f.envAt k (gOf σF env) st'.data).base r + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [hb]
        simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    obtain ⟨hl64, -, -⟩ := hlok
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hal 8 l 6 b8 hl64 le_rfl
    · exact hal 8 l 5 b8 (by omega) (by omega)
    · exact hal 8 l 4 b8 (by omega) (by omega)
    · exact hal 6 _ 5 b6 htal (by omega)
    · exact hal 6 _ 4 b6 (by omega) (by omega)
  · -- the frame's writes
    intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
    · exact .inr h
  · -- memory
    refine mem_leaf (fun _ _ => rfl) rfl hm hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
      fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    rw [hr] at hb
    cases hb
    dsimp only at h1 h2
    rw [h48] at h1 h2
    exact w_of_stack hpre (by omega) (by omega)

end

end

end ProverAsm.Bus.X64.VFold
