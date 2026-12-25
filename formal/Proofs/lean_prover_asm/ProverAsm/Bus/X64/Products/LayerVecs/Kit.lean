module

public import ProverAsm.Bus.X64.Products.LayerVecs.Facts
public import ProverAsm.Bus.X64.Products.LayerVecs.Cuts

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the cuts' facts

The cuts' facts (`PH`, `PC`, `PO`, `PT`) and the state of the runtime along the glue (`Inv kd kx`:
the blocks of the first `kd` headers given back, the runtime's memory in `Xk kx`). A cut's outer
memory is `OutF` with the blocks up to the header the cut may free (`AtX`); at the next cut the
outer memory grows (`AtX.mono`), as the headers still to read are none of those blocks.

`regOk_*`: each region of a cut is the frame or bytes the glue only reads (`RegOk`). `load_hdr`: a
word of a header the glue loads is the entry's.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Kraken.Labels]

/-- The runtime at `σ` in `d`: the blocks of the first `kd` headers given back, its memory the
entry's, unmapped then, or in the blocks of the first `kx`. -/
def Inv (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (kd kx : Nat) (σ : RtState)
    (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 (Xk (hsOf m0) vs kx) σ d ∧ σ0.live.Perm (blk (hsOf m0) vs kd ++ σ.live)

/-- At `cH t`: inner header `j` (ghost 19), the headers left (21), the outer pointer (22), the
tree's header (20). -/
def PH (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (t j : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  j < nT m0 t ∧ g 19 = off (pT m0 t) (24 * j) ∧ (g 21).toNat = nT m0 t - j ∧ g 22 = pT m0 t ∧
    (0 < t → g 20 = off (reg m0 .rdi) (24 * t)) ∧ ∃ σ, Inv rt σ0 vs m0 (sT m0 t + j) (sT m0 t + j + 1) σ d

/-- At `cC t`: as `cH t`, inner header `j`'s block given back. -/
def PC (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (t j : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  j < nT m0 t ∧ g 19 = off (pT m0 t) (24 * j) ∧ (g 21).toNat = nT m0 t - j ∧ g 22 = pT m0 t ∧
    (0 < t → g 20 = off (reg m0 .rdi) (24 * t)) ∧ ∃ σ, Inv rt σ0 vs m0 (sT m0 t + j + 1) (sT m0 t + j + 1) σ d

/-- At `cO t`: every inner block of tree `t` given back; the next tree's header (23). -/
def PO (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  g 22 = pT m0 t ∧ (0 < t → g 20 = off (reg m0 .rdi) (24 * t)) ∧
    (t < 2 → g 23 = off (reg m0 .rdi) (24 * (t + 1))) ∧
    ∃ σ, Inv rt σ0 vs m0 (sT m0 t + nT m0 t) (sT m0 t + nT m0 t + 1) σ d

/-- At `cT t`: the trees before `t` done. -/
def PT (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  g 20 = off (reg m0 .rdi) (24 * t) ∧ ∃ σ, Inv rt σ0 vs m0 (sT m0 t) (sT m0 t + 1) σ d

theorem RtIn.monoX {rt : Runtime} {σ0 σ : RtState} {m0 d : MachineData} {X X' : BitVec 64 → Prop}
    (h : RtIn rt σ0 m0 X σ d) (hX : ∀ a, X a → X' a) : RtIn rt σ0 m0 X' σ d :=
  ⟨h.1, h.2.1, h.2.2.1, fun a ha => (h.2.2.2 a ha).imp_right (Or.imp_right (hX a))⟩

end

/-! ## The regions -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- A cut's state, its outer memory the blocks of the first `kx` headers. -/
abbrev AtX (k : Nat) (σ0 : RtState) (S : Nat) (vs : List VecHdr) (m0 : MachineData) (kx : Nat) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtF k m0 48 σ0 S (Xk (hsOf m0) vs kx) c P g st

theorem regOk_hdr (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {idx kx : Nat} {a : BitVec 64} {n sz : Nat}
    (h : (hsOf m0)[idx]? = some (a, n)) (hkx : kx ≤ idx + 1) (hsz : sz ≤ 24) :
    RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 a sz :=
  .inr fun _ hi => hdr_mine hpre h hkx (by omega)

theorem regOk_got (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {kx : Nat} :
    RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 (gotAddr "free") 8 :=
  .inr fun _ hi => got_mine hpre hi

omit [Host] in
theorem regOk_zero {X : BitVec 64 → Prop} {b : BitVec 64} : RegOk σ0 S m0 X 48 b 0 :=
  .inr fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem regOk_frame {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {X : BitVec 64 → Prop} (hA : At2 k m0 48 Out H c P g st) : RegOk σ0 S m0 X 48 (g 17) 56 :=
  .inl ⟨by rw [← hA.fixed.base]; bv_omega, rfl⟩

omit [Host] in
/-- A region of a cut's environment is one of its regions. -/
theorem regions_mem {c : Cut2} {env : Env} {g : Nat → BitVec 64} (henv : env.regions = c.regions g) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : env.regions[r]? = some (b, n)) : ∃ x ∈ c.rs, b = g x.1 ∧ n = x.2 := by
  rw [henv] at h
  obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  exact ⟨x, hx, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩

/-- The regions every cut of tree `t` has. -/
theorem regOk_base (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 Out H c P g st) {t kx : Nat} (ht : t < 3)
    (hrs : c.rs[2]? = some (18, 8)) (hl : c.S.labels.lookup (gotLabel "free") = some 2)
    (hkx0 : t = 0 → kx ≤ nT m0 0 + 1) (hkx : 0 < t → kx ≤ sT m0 t + nT m0 t + 1)
    (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)) {x : Nat × Nat} (hx : x ∈ baseRs t) :
    RegOk σ0 S m0 (Xk (hsOf m0) vs kx) 48 (g x.1) x.2 := by
  simp only [baseRs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl) | hx)
  · exact regOk_frame hA
  · unfold r1
    split
    · next h0 =>
      subst h0
      have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
      have h := hdr_outer m0 (t := 0) (by decide)
      rw [show off (reg m0 .rdi) (24 * 0) = reg m0 .rdi from BitVec.add_zero _] at h
      rw [h5]
      exact regOk_hdr hpre h (by simp only [sT, Nat.zero_add]; exact hkx0 rfl) le_rfl
    · exact regOk_zero
  · rw [got_ghost hA hrs hl]
    exact regOk_got hpre
  · split at hx
    · cases hx
    · next h0 =>
      obtain rfl := List.mem_singleton.mp hx
      have ht0 : 0 < t := Nat.pos_of_ne_zero h0
      rw [h20 ht0]
      exact regOk_hdr hpre (hdr_outer m0 ht) (hkx ht0) le_rfl

/-! ## The outer memory grows -/

/-- **The outer memory grows** to the blocks of the first `kx'` headers, the cut's regions none of
them. -/
theorem AtX.mono (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {kx kx' : Nat} (hk : kx ≤ kx')
    {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 kx c P g st) (hborn : c.born = [])
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xk (hsOf m0) vs kx') 48 b n)
    (hP : P' g st.data) : AtX k σ0 S vs m0 kx' c P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept,
    hA.frame.mono (fun a h => h.imp_right (Or.imp_right (Or.imp_left fun ho =>
      ho.imp_right (Or.imp_right (Xk_mono hk))))),
    fun r b n h _ i hi => ((hreg r b n h).facts (pre_rt hpre) hS (fun a ha => xk_off hpre ha) hi).2,
    fun r hr => (by rw [hborn] at hr; cases hr), hP⟩

omit [Host] in
theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- **A word of a header the glue loads** is the entry's. -/
theorem load_hdr (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {kx : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 kx c P g st) (hc : DirtyF 48 c = true) {r : Nat} {a : BitVec 64} {sz idx n o : Nat}
    (hb : (c.envAt k g st.data).regions[r]? = some (a, sz)) (h : (hsOf m0)[idx]? = some (a, n))
    (hkx : kx ≤ idx + 1) (ho : o + 8 ≤ 24) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 (wordOf m0.dmem (a + BitVec.ofNat 64 o) 8) := by
  have hk : ∀ i < 8, st.data.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      m0.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
    rw [addr_add]
    exact mineF_kept (pre_rt hpre) hS hA hc (hdr_mine hpre h hkx (by omega))
  have hw : WordAt (c.envAt k g st.data).mem0 ((c.envAt k g st.data).base r + BitVec.ofNat 64 o) 8
      (wordOf m0.dmem (a + BitVec.ofNat 64 o) 8) := by
    rw [Env.base_eq hb]
    refine ⟨fun i hi => ?_, wordOf_congr hk⟩
    show (st.data.dmem.get? _).isSome = true
    rw [hk i hi, addr_add]
    exact (hdr_mine hpre h hkx (by omega)).1
  exact load_of_wordAt hw

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
