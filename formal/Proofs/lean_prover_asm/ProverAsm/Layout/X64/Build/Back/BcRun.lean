module

public import ProverAsm.Layout.X64.Build.Back.BcFacts
public import ProverAsm.Layout.X64.Build.Back.EndFacts
public import ProverAsm.Layout.X64.Build.Back.FreeCall
public import ProverAsm.Layout.X64.Build.D3.Site
public import ProverAsm.Layout.X64.Build.Disp.Taken
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Layout.X64.Build.Back.EndModel
public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Layout.X64.Build.Back.EndCuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Heavy

/-!
# The bytecode counters (D5) (x86-64): the count of the tasks

`count_step` (2421 to 2447): the number of tasks, from the chunks' size, with the facts of the counters kept.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The tasks: `⌈n / w⌉`. -/
def nTsk (n w : Nat) : Nat := (n + w - 1) / w

end

public section

/-! ## The values -/

theorem mod64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

section
variable [Kraken.Labels] {E : Env}

theorem sum_eval {n w : Nat} (h1 : E.vars 275 = BitVec.ofNat 64 n) (h2 : E.vars 276 = BitVec.ofNat 64 w) (h0 : 0 < w)
    (hn : n + w < 2 ^ 64) :
    sumS.eval E = BitVec.ofNat 64 (n + w - 1) := by
  show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (E.vars 275) (E.vars 276)) (BitVec.ofNat 64 1) = _
  rw [h1, h2]
  change BitVec.ofNat 64 n + BitVec.ofNat 64 w - BitVec.ofNat 64 1 = _
  apply BitVec.eq_of_toNat_eq
  rw [← BitVec.ofNat_add, BitVec.toNat_sub, mod64 hn, mod64 (show 1 < 2 ^ 64 by decide),
      mod64 (show n + w - 1 < 2 ^ 64 by omega)]
  omega

end

/-! ## A leaf of D5 -/

theorem tgt5_plain {i : Nat} {t : Tgt} (h : tgt5 i = some t) : stopSites.contains i = false ∧ t.e.call = none := by
  unfold tgt5 at h
  split at h <;> cases h <;> exact ⟨by decide, rfl⟩

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m w : Nat}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {lim : List (Nat × Nat × Nat)}
      {lf : Leaf} {R : MachineState → Prop}
    {stp : Bool}

omit [Host] in
/-- **The edge of a leaf of a walk of D5**, to any target there. -/
theorem leaf5 (hlf : LeafIs A lim stp tgt5 lf) :
    ∀ t : Tgt, tgt5 t.e.B.i = some t → lf.stop = .at t.e.B.i → edgeT A lim t lf.S = true :=
  fun _ ht hs ↦ hlf.toEdge hs (tgt5_plain ht).1 ht

/-- Ghosts that the facts do not read. -/
theorem I5.ghost {d : MachineData} (I : I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g d)
    (he : ∀ j < 264, g' j = g j) :
    I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g' d :=
  ⟨fun j hj ↦ (he j hj).trans (I.old j hj), I.df, I.past, I.same, I.done⟩

/-- **An edge of S5 and D5.** -/
theorem edge5 (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins b
    l σ ba)
    (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h0 : A.rs[0]? = some (17, 2888 + 8))
      (h4 : A.rs[4]? = some (56, 1))
    (hm : m ≤ lenOf wins 4) {t : Tgt} (hna : t.na = []) (hnb : t.nb = []) (hs : lf.stop = .at t.e.B.i)
    (hok : edgeT A limF t lf.S = true)
    (hrs : t.e.B.rs.length ≤ pB (σB t.e lf.S) [] A t.e.B) (ho : ∀ q ∈ σB t.e lf.S, 264 ≤ q.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st') :
    AtT cd m0 t.e.B (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m)
        (gOf (σB t.e lf.S) (A.envAt cd g st.data)) st' := by
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  have I := hA.p
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := (I.base C).base.2.2.2.1
  exact hA.edge hmt hpc hok (fresh2_none hrs) (fun _ hq ↦ absurd (hna ▸ hq) List.not_mem_nil) (fun _ hq ↦
      absurd (hnb ▸ hq) List.not_mem_nil)
    fun hk hso hdf ↦ I.move h hS8 C hm (fun j hj ↦ gOf_low ho _ hj) hdf hk hso fun q hq ↦
        (inLimF h hA h0 h4 h56 hq).imp_right .inl

/-- The ghosts of a `div`: its quotient and its remainder. -/
theorem set2 (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h1 : ∀ p ∈ A.rs, p.1 ≠ 278 ∧ p.1 ≠ 279) (h2 : stFree (some 278) A.S = true ∧ stFree (some 279) A.S = true)
    (x y : BitVec 64) :
    ∃ g1, AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g1 st ∧ g1 278 = x ∧ g1 279 = y ∧
      ∀ j, j ≠ 278 → j ≠ 279 → g1 j = g j := by
  have I := hA.p
  refine ⟨setG (setG g 278 x) 279 y, At2.update (At2.update hA (by decide) (fun p hp ↦ (h1 p hp).1) h2.1 (fun _ ↦
      Iff.rfl)
    (I.ghost fun j hj ↦ setG_ne (by omega))) (by decide) (fun p hp ↦ (h1 p hp).2) h2.2 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega)]), ?_, setG_eq, fun j h1 h2 ↦ ?_⟩
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_ne h2, setG_ne h1]

/-! ## The set-up -/

omit [Host] in
/-- The window's ghosts where they stay. -/
theorem G5.keep (G : G5 wins ba w g) (h1 : g' 274 = g 274) (h2 : g' 275 = g 275) (h3 : g' 276 = g 276) :
    G5 wins ba w g' :=
  ⟨fun h ↦ h1.trans (G.ptr h), h2.trans G.len, h3.trans G.chunk, G.pos, G.le⟩

/-- **The tasks are counted** (2421 to 2447). -/
theorem count_step (hp : Placed code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (hA : AtT cd m0 c2421 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba 0) g st) (G : G5 wins ba w g) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtT cd m0 c2447 (I5 rt S σ0 T pool wp cell sc a tb m0 g0
        dS wins b l σ ba 0) g' st' ∧
      G5 wins ba w g' ∧ g' 277 = BitVec.ofNat 64 (nTsk (lenOf wins 4) w)) st := by
  have hn := C.small
  have h0 := G.pos
  have hw := G.le
  obtain ⟨g1, hA1, q1, q2, e1⟩ := set2 hA (by decide) (by decide +kernel) (BitVec.ofNat 64 ((lenOf wins 4 + w - 1) / w))
    (BitVec.ofNat 64 ((lenOf wins 4 + w - 1) % w))
  have G1 : G5 wins ba w g1 := G.keep (e1 _ (by decide) (by decide)) (e1 _ (by decide) (by decide))
      (e1 _ (by decide) (by decide))
  refine AtT.divWalk hp hA1 c2_ok div2445 div2439 (sum_eval G1.len G1.chunk h0 (by omega)) G1.chunk (by omega) (by
      omega) (fun _ hc ↦ nomatch hc) (by omega) q1 q2
    fun s hsm lf hc hlf st' hl ↦ ?_
  simp only [chkT, Bool.and_eq_true] at hc
  obtain ⟨⟨ho, hs⟩, c1⟩ := hc
  have hed := leaf5 hlf
  have hs := beq_iff_eq.1 hs
  obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2447 } }) ho (.inl hs) rfl
  refine .done _ ⟨_, edge5 h hS8 C hA1 rfl rfl (Nat.zero_le _) (t := { e := { B := c2447 } }) rfl rfl hs
      (hed _ rfl hs) o1
    (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl, G1.keep (gOf_low o2 _ (by decide)) (gOf_low o2 _ (by decide))
    (gOf_low o2 _ (by decide)), ?_⟩
  refine (gOf_some c1).trans ?_
  cases s with
  | false => exact q1
  | true =>
    have hlt := Nat.lt_of_le_of_lt (Nat.div_le_self (lenOf wins 4 + w - 1) w) (hsm rfl).1
    show UnOp.apply .trunc .W32 (g1 278) = _
    rw [q1]
    unfold nTsk
    generalize (lenOf wins 4 + w - 1) / w = x at hlt ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end

end

#guard_axioms count_step

end ProverAsm.Layout.X64.Build.Back
