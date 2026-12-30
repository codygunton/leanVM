module

public import ProverAsm.Layout.X64.Build.CutMoved
public import ProverAsm.Layout.X64.Build.T.Past
import ProverAsm.Layout.X64.Build.S2Run
import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs

/-!
# The build's facts after the pool's setup

A dispatch that finds no pool sets it up and goes on. `NewPool`: the state `e` after the setup, with the start `m1` that
has the pool (the moved start). The facts at the test of `POOL` (the state `d`, from the start `m0`) then hold at `e`
from `m1`:

- `NewPool.baseK`, `NewPool.bufMem`: the build's numbers, its buffers;
- `NewStart.cut`: a cut from S2's end on, at a memory that has the regions' bytes.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Runtime.X64.DispSite (keptRegs)
open ProverAsm.Layout.X64.Build.T
open ProverAsm.Layout.X64.Build.Jobs.PadTail (vecX_of_eq)
open ProverAsm.Model.Witness.Columns (Win Bufs)

set_option Elab.async false

@[expose] public section

/-- **A start with a pool, for the cuts**: `m1`, with the runtime at `σ1`, made from the start `m0`: the same registers,
return address, caller's word and ghosts. -/
structure NewStart [Host] (rt₀ : Runtime) (S : Nat) (σ1 : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (m0 m1 : MachineData) : Prop where
  two : 2 ≤ T
  pre : BuildPreAt none rt₀ S σ1 T pool wp cell tb sc proveBuildLoc a m1
  startRegs : m1.regs = m0.regs
  startRet : word m1.dmem (rspOf m0) = word m0.dmem (rspOf m0)
  pub : pubW m1 = pubW m0
  base : ∀ g x, PB k (tb + addrOf inTaskDtpoffLabel) m0 g x → PB k (tb + addrOf inTaskDtpoffLabel) m1 g x
  /-- `POOL`'s region, the only one of 12 bytes, shares no byte with another. -/
  sep : ∀ x ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0, x.2 ≠ 12 → ∀ q, InRange x.1 x.2 q →
    ¬ InRange (addrOf poolLabel) 12 q

/-- **After the setup**: `d` is the state at the test of `POOL`, `e` the state where the dispatch goes on. The runtime
was at `σ0` at the start `m0` and at `σ` at `d`; it is at `σ'` at `e`, and the start with the pool is `m1`, with the
runtime at `σ1`. -/
structure NewPool [Host] (rt rt₀ : Runtime) (S : Nat) (σ0 σ1 σ σ' : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (m0 m1 d e : MachineData) : Prop
    extends NewStart rt₀ S σ1 T pool wp cell tb sc a k m0 m1 where
  past : PastAt none rt S σ1 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m1 σ' e
  rsp : rspOf e = rspOf m0
  df : e.df = false
  regs : ∀ r ∈ keptRegs, reg e r = reg d r
  /-- The bytes of the cuts' regions, but `POOL`'s and the 8 bytes below the frame. -/
  keep : ∀ q, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → ¬ InRange (addrOf poolLabel) 12 q →
    ¬ InRange (rspOf m0 - 8#64) 8 q → e.dmem.get? q = d.dmem.get? q
  mapped : ∀ q, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → (e.dmem.get? q).isSome
  /-- The blocks that the build got before the setup. -/
  fresh : ∀ b ∈ σ.live, b ∉ σ0.live → b ∈ σ'.live ∧ b ∉ σ1.live ∧ ∀ q, InRange b.1 b.2 q → σ1.own q ∧
    e.dmem.get? q = d.dmem.get? q

/-- What the setup may change of a cut's regions: the 8 bytes below the frame, `POOL`'s. -/
def chgP : List (Nat × Nat × Nat) := [(0, 0, 8), (10, 0, 12)]

end

public section

section
variable [Host] {rt rt₀ : Runtime} {S : Nat} {σ0 σ1 σ σ' σc : RtState} {T T0 : Nat} {pool wp cell tb : BitVec 64} {sc
    : Scratches}
  {a : BuildArgs} {k : Nat} {m0 m1 d e dc : MachineData} {g : Nat → BitVec 64} {ba : BufAddrs} {b : Bufs} {wins : Array
      Win}

/-- **The build's numbers after the setup**, from those in any memory `dc` that has `g_powers`' words. -/
theorem NewPool.baseK {x : MachineData} (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d e)
    (hB : BaseK T k a tb (tb + addrOf inTaskDtpoffLabel) m0 g dc) (hdf : x.df = dc.df)
    (hg : ∀ q, InRange (gbOf g).1 (gbOf g).2 q → x.dmem.get? q = dc.dmem.get? q) :
    BaseK T k a tb (tb + addrOf inTaskDtpoffLabel) m1 g x := by
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b5', b6, b7, b8, b9⟩, hp⟩ := hB.keep (g' := g) (d' := x) (fun _ _ ↦ rfl) hdf hg
  exact ⟨⟨N.base g x b0, b1, b2, b3, b4, b5, b5', b6, b7, b8, b9⟩, hp.trans N.pub.symm⟩

/-- **The build's buffers after the setup**, at a memory `x` with their blocks' bytes. `hbf`: the slots written so far.
-/
theorem NewPool.bufMem {x : MachineData} (N : NewPool rt rt₀ S σ0 σ1 σ σ' T pool wp cell tb sc a k m0 m1 d e)
    (hb : BufMem σ0 m0 a g ba b wins σc dc) (hl : ∀ y ∈ blocksE g ba b, 0 < y.2 → y ∈ σ.live)
    (hm : ∀ y ∈ blocksE g ba b, 0 < y.2 → Mapped x.dmem y.1 y.2)
    (hs : ∀ y ∈ keptB g, ∀ q, InRange y.1 y.2 q → x.dmem.get? q = dc.dmem.get? q) (hbf : BufsAt x.dmem ba b) :
    BufMem σ1 m1 a g ba b wins σ' x := by
  have h36 : LeanVM.Protocol.Verifier.keccakOutputWords = 36 := by decide
  have h27 : LeanVM.Protocol.Verifier.keccakInputWords = 27 := by decide
  refine ⟨hb.q, fun w hw ↦ vecX_of_eq (hb.words w hw) fun i hi ↦ ?_,
      fun v hv ↦ vecX_of_eq (hb.inputs v hv) fun i hi ↦ ?_,
    fun y hy h0 ↦ ?_, hb.apart, hb.wins.keep fun i hi ↦ ?_, hbf⟩
  · refine hs (g 98, 864) (by simp [keptB]) _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · refine hs (g 99, 648) (by simp [keptB]) _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · have f := hb.fresh y hy h0
    obtain ⟨l1, l2, l3⟩ := N.fresh y (hl y hy h0) f.2.1
    exact ⟨l1, l2, hm y hy h0, f.2.2.2.1, fun i hi ↦ .inl (l3 _ (inR _ hi)).1⟩
  · exact hs (g 173, 16 * nCols) (by simp [keptB]) _ (inR _ (by unfold nCols; omega))

omit [Host] in
/-- No slot is written before `split_stack`. -/
theorem bufsAt_bufs0 {n s : Nat} {x : DataMem} : BufsAt x ba (bufs0 n s) := by
  obtain ⟨h1, h2, h3⟩ := bufs0_none n s
  exact ⟨fun j v h ↦ absurd h (h1 j v), fun w j v h ↦ absurd h (h2 w j v), fun w j v h ↦ absurd h (h3 w j v)⟩

omit [Host] in
/-- Only region 10 has 12 bytes. -/
theorem region_size {A : Cut2} (hAr : A.rs = rsE) {r : Nat} {b : BitVec 64} {n : Nat}
    (hrb : (A.regions g)[r]? = some (b, n)) (h10 : r ≠ 10) : n ≠ 12 := by
  have key : ∀ r < 24, r ≠ 10 → ∀ q, rsE[r]? = some q → q.2 ≠ 12 := by decide +kernel
  rw [Cut.regions_get, hAr] at hrb
  have hlt : r < 24 := by
    rcases Nat.lt_or_ge r 24 with h | h
    · exact h
    · rw [List.getElem?_eq_none (show rsE.length ≤ r from h)] at hrb
      cases hrb
  cases hq : rsE[r]? with
  | none => rw [hq] at hrb; cases hrb
  | some q =>
    rw [hq] at hrb
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    exact key r hlt h10 q hq

omit [Host] in
/-- A block's region is one of the kept blocks. -/
theorem region_blk {A : Cut2} (hAr : A.rs = rsE) {r : Nat} {b : BitVec 64} {n : Nat}
    (hrb : (A.regions g)[r]? = some (b, n)) (hb : r ∈ blkR) : ∃ y ∈ keptB g, y = (b, n) := by
  rw [Cut.regions_get, hAr] at hrb
  simp only [blkR, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨(g 98, 864), by simp [keptB], Option.some.inj hrb⟩
  · exact ⟨(g 99, 648), by simp [keptB], Option.some.inj hrb⟩
  · exact ⟨(g 173, 16 * nCols), by simp [keptB], Option.some.inj hrb⟩

/-- Another region is one of the start's. -/
theorem region_mem {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState} (hA : AtT k m0 A P g st)
    (hAr : A.rs = rsE) (hAl : A.labels = labs1) (H : BaseK T0 k a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.regions g)[r]? = some (b, n)) (hb : r ∉ blkR) :
    (b, n) ∈ keptRegions (tb + addrOf inTaskDtpoffLabel) m0 := by
  obtain ⟨⟨-, h18, h19, h56, -, -⟩, -, -, h87, h165, -, -, -⟩ := H.toBaseE
  by_cases h19' : r < 19
  · exact List.mem_append_left _ (s1_region_mem (rest := [(87, 16), (98, 864), (99, 648), (165, 16), (173,
      16 * nCols)]) hA
      hAr hAl ⟨h18, h19, h56⟩ h19' hrb)
  rw [Cut.regions_get, hAr] at hrb
  have hlt : r < 24 := by
    rcases Nat.lt_or_ge r 24 with h | h
    · exact h
    · rw [List.getElem?_eq_none (show rsE.length ≤ r from h)] at hrb
      cases hrb
  simp only [blkR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  rcases (show r = 19 ∨ r = 22 by omega) with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 87, 16) = some (b, n) from hrb))
    rw [h87]
    simp [keptRegions]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 165, 16) = some (b, n) from hrb))
    rw [h165]
    simp [keptRegions]

/-- **A cut after the setup**, from the moved start: `A` with its regions, words and registers, at the state `x`, from
`A` at `st`. The registers' values read no memory. -/
theorem NewStart.cut {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {st x : MachineState}
    (N : NewStart rt₀ S σ1 T pool wp cell tb sc a k m0 m1) (hA : AtT k m0 A P g st) (hAr : A.rs = rsE)
    (hAl : A.labels = labs1) (hv : A.vregs = []) (hro : 0 ∉ A.ro) (hok : moveOk A chgP = true)
    (H : BaseK T0 k a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data) (hpc : x.pc = Host.addrOf (k + A.i))
    (hr : ∀ p ∈ A.regs, A.S.reg p.1 = some p.2 ∧ flat p.2 = true ∧ reg x.data p.1 = reg st.data p.1)
    (hk : ∀ q, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → ¬ InRange (addrOf poolLabel) 12 q →
      ¬ InRange (rspOf m0 - 8#64) 8 q → x.data.dmem.get? q = st.data.dmem.get? q)
    (hks : ∀ q, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → (x.data.dmem.get? q).isSome)
    (hb : ∀ y ∈ keptB g, ∀ q, InRange y.1 y.2 q → x.data.dmem.get? q = st.data.dmem.get? q ∧
        (x.data.dmem.get? q).isSome)
    (hP : P' g x.data) : AtT k m1 A P' g x := by
  have hr0 : (A.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA (by rw [hAr]; rfl) st.data
  refine cut_moved hA N.startRegs N.startRet rfl rfl rfl rfl rfl rfl hv rfl hok hpc (fun p hp ↦ ?_)
    (fun r b n hrb i hi hC ↦ ?_) (fun r b n hrb i hi ↦ ?_) hP
  · obtain ⟨h1, h2, h3⟩ := hr p hp
    exact h3.trans ((hA.m.regs _ _ h1).trans
      (eval_flat (E := A.envAt k g x.data) (E' := A.envAt k g st.data) rfl (fun _ ↦ rfl) _ h2))
  · by_cases hbk : r ∈ blkR
    · obtain ⟨y, hy, rfl⟩ := region_blk hAr hrb hbk
      exact (hb _ hy _ (inR _ hi)).1
    have hmem := region_mem hA hAr hAl H hrb hbk
    have hnw := hA.wf.noWrap r b n hrb
    have e : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    refine hk _ ⟨_, hmem, inR _ hi⟩ ?_ fun h8 ↦ ?_
    · by_cases h10 : r = 10
      · subst h10
        rw [Cut.regions_get, hAr] at hrb
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 81, 12) = some (b, n) from hrb))
        exact absurd ⟨Nat.zero_le _, hi⟩ (hC (10, 0, 12) (by simp [chgP]) rfl)
      · exact N.sep _ hmem (region_size hAr hrb h10) _ (inR _ hi)
    · have hfb : (Fragment.fragBase m0).toNat + 2896 ≤ 2 ^ 64 := hA.wf.noWrap 0 _ _ hr0
      have h8 : InRange (Fragment.fragBase m0) 8 (b + BitVec.ofNat 64 i) := h8
      rw [Sym.inRange_iff (by omega), e] at h8
      by_cases h0 : r = 0
      · subst h0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hrb))
        exact hC (0, 0, 8) (by simp [chgP]) rfl ⟨Nat.zero_le _, by show i < 8; omega⟩
      · have hd := hA.wf.disjointOf 0 r _ _ _ _ hro (Ne.symm h0) hr0 hrb
        omega
  · rcases reg_cls hA hAr hAl H (show (A.envAt k g st.data).regions[r]? = _ from hrb) hi with hq | ⟨y, hy, hin⟩
    · exact hks _ hq
    · exact (hb y hy _ hin).2

end

end

#guard_axioms NewPool.baseK
#guard_axioms NewPool.bufMem
#guard_axioms NewStart.cut

end ProverAsm.Layout.X64.Build.Disp
