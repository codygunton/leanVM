module

public import ProverAsm.Bus.X64.Sret.Held
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Call2
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# Functions that allocate their result: from cut to cut

`AtS A bl P g st`: the machine is at the cut `A` and the state is `Held` with the blocks `bl g`. The cut's first region
is the frame, its second the result. Each further region is read-only, bytes that nobody writes (`Rd`), or the one born
region, a window of one of the blocks (`RegsOk`). `Tgt` is what a rule asks at the next cut. The rules:

- `Ctx.atS`: the entry;
- `AtS.edge`: a walk's leaf at a cut;
- `AtS.call`: a call; its run may end in a stop `Stp`; `AtS.malloc`: the call of `malloc`;
- `AtS.exit`: the return.

The checks `edgeCk`, `callCk` and `limsOk` are decided on the cuts.
-/

namespace ProverAsm.Bus.X64.Sret

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.KeccakGkr (scratch_iff scratchRet_iff inRange_num toNat_sub_of_le not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the function does not own: a byte that the runtime may hand out, or of the stack below the frame. -/
def Out (S fsz : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  Src σ0 m0 a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a

/-- No heap memory is dirty by itself. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **The regions of `B` from the third on**: read-only bytes, or a window of one of the blocks `bl`. -/
def RegsOk (S rsz : Nat) (σ0 : RtState) (m0 : MachineData) (B : Cut2) (g : Nat → BitVec 64) (bl : List Blk) : Prop :=
  ∀ r, 2 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
    ((r ∈ B.ro ∧ r ∉ B.born ∧ ∀ i < n, Rd S rsz σ0 m0 (b + BitVec.ofNat 64 i)) ∨
      (r ∈ B.born ∧ ∀ i < n, InRegions bl (b + BitVec.ofNat 64 i)))

/-- The block of `sz` bytes that `malloc` returned: none for a null pointer. -/
def mal (p : BitVec 64) (sz : Nat) : List Blk := if p = 0 then [] else [(p, sz)]

/-- **At the cut `A`**, the blocks `bl`, the memory as `P` says. -/
abbrev AtS [Host] (k : Nat) (rt : Runtime) (S fsz rsz : Nat) (σ0 : RtState) (m0 : MachineData) (A : Cut2)
    (bl : (Nat → BitVec 64) → List Blk) (P : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k m0 fsz (Out S fsz σ0 m0) NoH A
    (fun g d ↦ ∃ σ, Held rt S rsz σ0 m0 (bl g) σ d ∧ RegsOk S rsz σ0 m0 A g (bl g) ∧ P g d.dmem) g st (rtRel σ0.own)

/-- **What a rule asks at the next cut `B`**: its regions, aliases, bounds and facts. -/
structure Tgt [Host] (k S rsz : Nat) (σ0 : RtState) (m0 : MachineData) (B : Cut2) (g : Nat → BitVec 64)
    (bl : List Blk) (P : (Nat → BitVec 64) → DataMem → Prop) (d : MachineData) : Prop where
  regs : RegsOk S rsz σ0 m0 B g bl
  al : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2
  bd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g d)).toNat < q.2
  p : P g d.dmem

/-! ## The checks -/

/-- A range of writes: in the frame, the result, or the born region. -/
def limOk (fsz rsz : Nat) (A : Cut2) (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ if q.1 = 0 then fsz else if q.1 = 1 then rsz else
    if A.born.contains q.1 then sizeAt A.toCut q.1 else 0)

/-- The first regions are the frame and the result; at most one region is born. -/
def rsOk (fsz rsz : Nat) (A : Cut2) : Bool :=
  decide (A.rs[0]? = some (17, fsz + 8)) && decide (A.rs[1]? = some (5, rsz)) && decide (A.born.length ≤ 1) &&
    A.born.all fun r ↦ decide (2 ≤ r)

/-- The frame and the result are dirty. -/
def dirtyOk (fsz rsz : Nat) (B : Cut2) : Bool := decide ((0, 0, fsz) ∈ B.dirty) && decide ((1, 0, rsz) ∈ B.dirty)

/-- The check of an edge. -/
def edgeCk (fsz rsz : Nat) (A B : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  rsOk fsz rsz A && rsOk fsz rsz B && dirtyOk fsz rsz B && (A.dirty ++ lim).all (limOk fsz rsz A)

/-- The check of a call: the leaf writes the frame and the result only, RSP is the frame's base. -/
def callCk (fsz rsz : Nat) (A B : Cut2) (Sy : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeCk fsz rsz A B lim && lim.all (fun q ↦ decide (q.1 < 2)) && decide (Sy.reg .rsp = some (.ptr 0 0)) &&
    decide (8 ≤ fsz)

/-- The check of the writes at the return. -/
def limsOk (fsz rsz : Nat) (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  rsOk fsz rsz A && lim.all (limOk fsz rsz A)

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc fsz rsz : Nat} {σ0 σ : RtState} {ro : List Blk}
  {m0 : MachineData} {A B : Cut2} {bl bl' : (Nat → BitVec 64) → List Blk}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st st1 st' : MachineState} {Sy : SState}
  {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}

/-! ## The regions -/

theorem AtS.base0 (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st) : g 17 = base fsz m0 := by
  unfold base
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

theorem AtS.base1 (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st) : g 5 = reg m0 .rdi := hA.fixed.regs .rdi

theorem rs_get {n : Nat} {q : Nat × Nat} (h : A.rs[n]? = some q) (g : Nat → BitVec 64) :
    (A.regions g)[n]? = some (g q.1, q.2) := by rw [Cut.regions_get, h]; rfl

/-- **A byte that the function writes** is the frame's, the result's or the born region's. -/
theorem AtS.range0 (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st) (hr : rsOk fsz rsz A = true)
    (hl : lim.all (limOk fsz rsz A) = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    Mine fsz rsz m0 a ∨ ∃ r ∈ A.born, ∃ b n, (A.regions g)[r]? = some (b, n) ∧ InRange b n a := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := hr
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [limOk, decide_eq_true_eq] at hq'
  have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
  have hsz := sizeAt_of hb'
  have hw := hA.wf.noWrap _ _ _ hb
  have hin : q.2.2 ≤ sz → InRange b sz a := fun h ↦ (ProverX64V3Clmul.Runtime.inRange_iff hw).mpr (by omega)
  split at hq'
  · rename_i e
    rw [e, rs_get h0] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine .inl (.inl ?_)
    rw [← hA.base0, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  · split at hq'
    · rename_i e
      rw [e, rs_get h1] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine .inl (.inr ?_)
      rw [← hA.base1]
      exact hin hq'
    · split at hq'
      · rename_i e
        exact .inr ⟨q.1, by simpa using e, b, sz, hb', hin (hsz ▸ hq')⟩
      · omega

/-- **A byte that the function writes** is the frame's, the result's or a block's. -/
theorem AtS.range (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st) (hr : rsOk fsz rsz A = true)
    (hl : lim.all (limOk fsz rsz A) = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    Mine fsz rsz m0 a ∨ InRegions (bl g) a := by
  refine (hA.range0 hr hl ha).imp_right fun ⟨r, hbo, b, n, hb, hin⟩ ↦ ?_
  simp only [rsOk, Bool.and_eq_true] at hr
  obtain ⟨σ, -, hrg, -⟩ := hA.p
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange hin
  exact ((hrg r (of_decide_eq_true (List.all_eq_true.mp hr.2 r hbo)) b n hb).2.2.resolve_left fun h ↦
    h.2.1 hbo).2 i hi

/-- **A block's byte outside the born region** keeps its value across a leaf. -/
theorem AtS.kept_blk (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hl : limsOk fsz rsz A lim = true) (hw : writesWithin Sy lim = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (H : Held rt S rsz σ0 m0 (bl g) σ st.data) {a : BitVec 64}
    (ha : InRegions (bl g) a) (hn : ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ¬ InRange b n a) :
    st'.data.dmem.get? a = st.data.dmem.get? a := by
  simp only [limsOk, Bool.and_eq_true] at hl
  refine hm.sameOutside_within hA.wf hw a fun h ↦ ?_
  rcases hA.range0 hl.1 hl.2 h with h | ⟨r, hr, b, n, hb, hin⟩
  · exact (C.mine h).2.1 (H.block_byte ha).2.2.2
  · exact hn r hr b n hb hin

/-- The function's writes, in the next cut. -/
theorem AtS.lim_cov (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hr : rsOk fsz rsz A = true) (hrB : rsOk fsz rsz B = true) (hd : dirtyOk fsz rsz B = true)
    (hl : lim.all (limOk fsz rsz A) = true) {g' : Nat → BitVec 64} (h17 : g' 17 = g 17) (h5 : g' 5 = g 5)
    {d : MachineData} {a : BitVec 64} (ha : InLim (A.envAt k g st.data) lim a) :
    InLim (B.envAt k g' d) B.dirty a ∨ Out S fsz σ0 m0 a := by
  obtain ⟨σ, H, -, -⟩ := hA.p
  simp only [dirtyOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hrB
  obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := hrB
  rcases hA.range hr hl ha with (h | h) | h
  · left
    obtain ⟨s1, s2, s3, s4⟩ := C.stack
    rw [inRange_num s4 (by omega)] at h
    refine ⟨_, hd.1, g' 17, fsz + 8, rs_get h0 _, ?_⟩
    rw [h17, hA.base0, s4]
    simp only
    omega
  · left
    rw [ProverX64V3Clmul.Runtime.inRange_iff C.res.1.1] at h
    refine ⟨_, hd.2, g' 5, rsz, rs_get h1 _, ?_⟩
    rw [h5, hA.base1]
    simp only
    omega
  · exact .inr (.inl (H.block_byte h).2.2.2)

/-- **The regions of the next cut are well formed.** -/
theorem fresh_of (C : Ctx rt S fsz rsz σ0 ro m0) (hrB : rsOk fsz rsz B = true) {g' : Nat → BitVec 64}
    (h17 : g' 17 = base fsz m0) (h5 : g' 5 = reg m0 .rdi) {d : MachineData} {b' : List Blk}
    (H : Held rt S rsz σ0 m0 b' σ d) (hreg : RegsOk S rsz σ0 m0 B g' b') {p : Nat} (hp : 2 ≤ p) :
    Fresh2 m0 d (Out S fsz σ0 m0) B g' p := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hrB
  obtain ⟨⟨⟨h0, h1⟩, hb1⟩, -⟩ := hrB
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  intro r hpr b n hb
  obtain ⟨hn, hnw, hk⟩ := hreg r (hp.trans hpr) b n hb
  have hR : ∀ r2 b2 n2, (B.regions g')[r2]? = some (b2, n2) → r2 < 2 → 0 < n2 ∧ ∀ i < n2,
      scratchRet m0 S (b2 + BitVec.ofNat 64 i) ∨ InRange (reg m0 .rdi) rsz (b2 + BitVec.ofNat 64 i) :=
    fun r2 b2 n2 hb2 h2 ↦ by
    obtain rfl | rfl : r2 = 0 ∨ r2 = 1 := by omega
    · rw [rs_get h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      refine ⟨by omega, fun i hi ↦ .inl ?_⟩
      have := inRange_base (a := g' 17) hi
      rw [h17, inRange_num s4 (by omega)] at this
      rw [h17, scratchRet_iff s1 s2]
      omega
    · rw [rs_get h1, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact ⟨C.rpos, fun i hi ↦ .inr (h5 ▸ inRange_base hi)⟩
  refine ⟨fun i hi ↦ ?_, hnw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun hnb i hi h ↦ ?_, fun hbo i hi ↦ ?_⟩
  · rcases hk with h | h
    · exact H.kept (h.2.2 i hi).not_src
    · exact (H.block_byte (h.2 i hi)).1
  · -- the common byte of two regions
    by_contra hc
    have hn2 : 0 < n2 := by
      by_cases h2 : r2 < 2
      · exact (hR r2 b2 n2 hb2 h2).1
      · exact (hreg r2 (by omega) b2 n2 hb2).1
    obtain ⟨a, ⟨e1, e2⟩, e3, e4⟩ := common_of_not_apart hn hn2 hc
    obtain ⟨i, hi, rfl⟩ := addr_of_range e1 e2
    obtain ⟨j, hj, e⟩ := addr_of_range e3 e4
    have hsrc : r ∈ B.born → Src σ0 m0 (b + BitVec.ofNat 64 i) := fun hbo ↦
      (hk.resolve_left fun h ↦ h.2.1 hbo).2 i hi |> fun h ↦ (H.block_byte h).2.2.2
    by_cases h2 : r2 < 2
    · have h3 := (hR r2 b2 n2 hb2 h2).2 j hj
      rw [← e] at h3
      rcases hk with h | h
      · exact h3.elim (h.2.2 i hi).2.2.1 (h.2.2 i hi).2.2.2
      · exact h3.elim (fun h3 ↦ (C.stack_byte h3).2.1 (hsrc h.1)) fun h3 ↦ (C.res_byte h3).2.1 (hsrc h.1)
    · rcases (hreg r2 (by omega) b2 n2 hb2).2.2 with h' | h'
      · have h3 := h'.2.2 j hj
        rw [← e] at h3
        rcases hk with h | h
        · exact hro.elim (fun h1 ↦ h1 h.1) fun h1 ↦ h1 h'.1
        · exact h3.not_src (hsrc h.1)
      · have h3 := (H.block_byte (h'.2 j hj)).2.2.2
        rw [← e] at h3
        rcases hk with h | h
        · exact (h.2.2 i hi).not_src h3
        · refine hne ?_
          match hB : B.born, hb1, h.1, h'.1 with
          | [], _, h, _ => cases h
          | [x], _, h, h' => rw [List.mem_singleton.mp h, List.mem_singleton.mp h']
          | _ :: _ :: _, h, _, _ => simp at h
  · have h2 := (hk.resolve_right fun h' ↦ hnb h'.1).2.2 i hi
    refine h.elim h2.not_src fun h ↦ h2.2.2.1 ?_
    rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h
    rw [scratchRet_iff s1 s2]
    omega
  · exact .inl (.inl (H.block_byte ((hk.resolve_left fun h ↦ h.2.1 hbo).2 i hi)).2.2.2)

/-! ## The rules -/

/-- **The state after a leaf.** -/
theorem AtS.leaf (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hr : rsOk fsz rsz A = true) (hl : lim.all (limOk fsz rsz A) = true) (hw : writesWithin Sy lim = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (H : Held rt S rsz σ0 m0 (bl g) σ st.data) :
    Held rt S rsz σ0 m0 (bl g) σ st'.data :=
  H.leaf C (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) hm.df fun _ h ↦ hA.range hr hl h

/-- **A walk's leaf at a cut.** -/
theorem AtS.edge (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σs A B 2 Sy lim = true) (hck : edgeCk fsz rsz A B lim = true)
    (hbl : bl' (gOf σs (A.envAt k g st.data)) = bl g)
    (hT : ∀ σ, Held rt S rsz σ0 m0 (bl g) σ st.data → Held rt S rsz σ0 m0 (bl g) σ st'.data →
      RegsOk S rsz σ0 m0 A g (bl g) → P g st.data.dmem →
      Tgt k S rsz σ0 m0 B (gOf σs (A.envAt k g st.data)) (bl g) P' st'.data) :
    AtS k rt S fsz rsz σ0 m0 B bl' P' (gOf σs (A.envAt k g st.data)) st' := by
  simp only [edgeCk, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hr, hrB⟩, hd⟩, hl⟩ := hck
  have hll : lim.all (limOk fsz rsz A) = true := by
    rw [List.all_append, Bool.and_eq_true] at hl; exact hl.2
  obtain ⟨σ, H, hrg, hP⟩ := hA.p
  have hw := hok
  simp only [edgeOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩ := hw
  have H' := hA.leaf C hr hll hw hm H
  obtain ⟨t1, t2, t3, t4⟩ := hT σ H H' hrg hP
  have hlow : ∀ j < 18, gOf σs (A.envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf
    rw [fixed_sv hfx hj]
    rfl
  have h17 := hlow 17 (by decide)
  have h5 := hlow 5 (by decide)
  refine hA.next_out hm hpc hok (fresh_of C hrB (h17.trans hA.base0) (h5.trans hA.base1) H' t1 le_rfl) t2 t3
    (fun a h ↦ ?_) ⟨σ, by rw [hbl]; exact H', by rw [hbl]; exact t1, t4⟩
  refine h.elim (fun h ↦ ?_) False.elim
  exact (hA.lim_cov C hr hrB hd hl h17 h5 h).imp_right .inr

/-- **A call**, to the cut `B` after it, or to a stop of the callee. -/
theorem AtS.call (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {Stp : MachineState → Prop}
    {Pre : RtState → MachineData → Prop} {Post : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ m, Pre σ m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post σ m st.data) ∨ Stp st) ⟨m, Kraken.label! l⟩)
    {res : List (Reg64 × Nat)} (hok : callOk2 σs res [] A B B.rs.length Sy lim [] [] = true)
    (hck : callCk fsz rsz A B Sy lim = true) (hSc : Sc + fsz ≤ S)
    (hPre : ∀ σ, Held rt S rsz σ0 m0 (bl g) σ st1.data → RtPre rt Sc σ st1.data → P g st.data.dmem →
      Held rt S rsz σ0 m0 (bl g) σ st.data → rspOf st1.data = base fsz m0 → Pre σ st1.data)
    (hPost : ∀ σ d2, Held rt S rsz σ0 m0 (bl g) σ st.data → Held rt S rsz σ0 m0 (bl g) σ st1.data →
      RegsOk S rsz σ0 m0 A g (bl g) → P g st.data.dmem → Post σ st1.data d2 → ∃ σ2 came,
        Eff rt Sc σ σ2 came st1.data d2 ∧ (Held rt S rsz σ0 m0 (came ++ bl g) σ2 d2 →
          (∀ a, InRegions (bl g) a → d2.dmem.get? a = st.data.dmem.get? a) →
          bl' (gC σs res [] (A.envAt k g st.data) d2) = came ++ bl g ∧
          Tgt k S rsz σ0 m0 B (gC σs res [] (A.envAt k g st.data) d2) (came ++ bl g) P' d2)) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtS k rt S fsz rsz σ0 m0 B bl' P' g' st2) ∨ Stp st2) st1 := by
  simp only [callCk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨hck, hl2⟩, hrsp⟩, h8⟩ := hck
  simp only [edgeCk, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hr, hrB⟩, hd⟩, hl⟩ := hck
  have hll : lim.all (limOk fsz rsz A) = true := by
    rw [List.all_append, Bool.and_eq_true] at hl; exact hl.2
  obtain ⟨σ, H0, hrg, hP⟩ := hA.p
  have hw := hok
  simp only [callOk2, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs18, he18⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, -⟩, -⟩ := hw
  have H := hA.leaf C hr hll hw hm H0
  have hr0 := hr
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr0
  obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := hr0
  have hsp : rspOf st1.data = base fsz m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) (b := g 17) (n := fsz + 8) (rs_get h0 _), hA.base0]
    exact BitVec.add_zero _
  have hrt := H.rtPre C hsp hSc h8
  -- the leaf before the call changed no block
  have hblk : ∀ a, InRegions (bl g) a → st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ by
    refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, hin⟩ ↦ ?_
    have h3 := of_decide_eq_true (List.all_eq_true.mp hl2 q hq)
    have h4 : lim.all (limOk fsz rsz A) = true := hll
    obtain ⟨b, sz, hb, hlo, hhi⟩ := hin
    have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    have hmine : Mine fsz rsz m0 a := by
      have h5 := List.all_eq_true.mp h4 q hq
      simp only [limOk, decide_eq_true_eq] at h5
      have hw' := hA.wf.noWrap _ _ _ hb
      obtain e | e : q.1 = 0 ∨ q.1 = 1 := by omega
      · rw [ite_eq_left e] at h5
        rw [e, rs_get h0] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine .inl ?_
        rw [← hA.base0, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega
      · rw [ite_eq_right (by omega), ite_eq_left e] at h5
        rw [e, rs_get h1] at hb'
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        refine .inr ?_
        rw [← hA.base1, ProverX64V3Clmul.Runtime.inRange_iff hw']
        omega
    exact (C.mine hmine).2.1 (H0.block_byte ha).2.2.2
  refine (At2.callS hA hm hpc (hspec σ) (hPre σ H hrt hP H0 hsp) rfl hok
    (P' := fun g d ↦ ∃ σ, Held rt S rsz σ0 m0 (bl' g) σ d ∧ RegsOk S rsz σ0 m0 B g (bl' g) ∧ P' g d.dmem) (H' := NoH)
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone) fun st2 hq ↦ ?_).mono
      fun st2 h ↦ h.imp_left fun h ↦ ⟨_, h⟩
  obtain ⟨σ2, came, E, hT⟩ := hPost σ st2.data H0 H hrg hP hq
  obtain ⟨H', hsame⟩ := H.call C hsp hSc h8 E
  obtain ⟨hbl, t1, t2, t3, t4⟩ := hT H' fun a ha ↦ (hsame a ha).trans (hblk a ha)
  have hRc : ∀ a, (σ.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone) → Out S fsz σ0 m0 a := by
    rintro a (h | h | h)
    · exact .inl (H.own h)
    · exact .inr (C.callee_out hsp hSc h)
    · exact .inl (H.none_now h)
  have hlow : ∀ j < 18, gC σs res [] (A.envAt k g st.data) st2.data j = g j := fun j hj ↦ by
    have hx : (exOf res []).contains j = false := by
      cases h : (exOf res []).contains j with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp he18 j (by simpa using h)
        simp only [decide_eq_true_eq] at this
        omega
    rw [gC_gok σs res [] (A.envAt k g st.data) st2.data j hx, fixed_sv hs18 hj]
    rfl
  have h17 := hlow 17 (by decide)
  have h5 := hlow 5 (by decide)
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ .inl (hRc a h), fun r b n hb i hi h ↦ ?_,
      KeptOff.map_rt E.frame.1 fun a h ↦ ?_, E.saved⟩,
    (fun c hc ↦ nomatch hc), fresh2_none le_rfl, t2, t3, fun a h ↦ ?_, σ2, by rw [hbl]; exact H',
    by rw [hbl]; exact t1, t4⟩
  · refine E.frame.2.2.2.1 a fun h ↦ ha ?_
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact h.elim
    · exact .inr (.inl (.inr (.inr h)))
  · by_cases hbo : r ∈ A.born
    · have h2r : 2 ≤ r := by
        simp only [rsOk, Bool.and_eq_true] at hr
        exact of_decide_eq_true (List.all_eq_true.mp hr.2 r hbo)
      have hpb := ((hrg r h2r b n hb).2.2.resolve_left fun h ↦ h.2.1 hbo).2 i hi
      obtain ⟨h1, h2, -, h4⟩ := H.block_byte hpb
      rcases h with h | h | h
      · exact h2 h
      · exact (C.stack_byte (C.callee_stack hsp hSc h8 (scratchRet_of_scratch h))).2.1 h4
      · exact not_isNone_of_isSome h1 h
    · exact hA.outer r b n hb hbo i hi (hRc _ h)
  · rcases h with h | h
    · exact ⟨.inl h, H.own h⟩
    · exact h.elim
  · refine h.elim (fun h ↦ ?_) False.elim
    rw [List.append_nil] at h
    exact (hA.lim_cov C hr hrB hd hl h17 h5 h).imp_right fun h ↦ .inr (.inl h)

/-- **A call of `malloc` for `sz` bytes**, its result the ghost `j`. -/
theorem AtS.malloc (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hmal : MallocSpec rt Sc) {j sz : Nat}
    (hok : callOk2 σs [(.rax, j)] [] A B B.rs.length Sy lim [] [] = true)
    (hck : callCk fsz rsz A B Sy lim = true) (hSc : Sc + fsz ≤ S)
    (hsz : P g st.data.dmem → (reg st1.data .rdi).toNat = sz ∧ 8 ≤ sz)
    (hT : ∀ σ σ2 d2, let g' := gC σs [(.rax, j)] [] (A.envAt k g st.data) d2
      Held rt S rsz σ0 m0 (bl g) σ st.data → RegsOk S rsz σ0 m0 A g (bl g) → P g st.data.dmem →
      Held rt S rsz σ0 m0 (mal (g' j) sz ++ bl g) σ2 d2 → (g' j = 0 → Host.refuses) ∧ (g' j ≠ 0 → (g' j).toNat % 8 = 0) →
      (∀ a, InRegions (bl g) a → d2.dmem.get? a = st.data.dmem.get? a) →
      bl' g' = mal (g' j) sz ++ bl g ∧ Tgt k S rsz σ0 m0 B g' (mal (g' j) sz ++ bl g) P' d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtS k rt S fsz rsz σ0 m0 B bl' P' g' st2) st1 := by
  refine (AtS.call (Stp := fun _ ↦ False) (Pre := fun σ m ↦ RtPre rt Sc σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m)
    (Post := fun σ m m' ↦ (∃ σ', Allocated rt Sc σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat) Host.refuses) ∧ m'.df = false) C hA hm hpc
    (fun σ m hp ↦ (hmal σ m hp).mono fun _ h ↦ .inl h) hok hck hSc
    (fun σ H hrt hP _ hsp ↦ ⟨hrt, by have := hsz hP; omega, .of (by rw [hsp]; exact C.al) H.df⟩) (bl' := bl') (P' := P')
    fun σ d2 H0 H hrg hP hq ↦ ?_).mono fun _ h ↦ h.elim id False.elim
  obtain ⟨⟨σ2, hal⟩, hdf⟩ := hq
  obtain ⟨hr1, h8⟩ := hsz hP
  rw [hr1] at hal
  have hgj : gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := by
    unfold gC
    simp only [List.find?_cons_of_pos, beq_self_eq_true]
  refine ⟨σ2, mal (reg d2 .rax) sz, eff_malloc hal hdf, fun H' hs ↦ ?_⟩
  have := hT σ σ2 d2 H0 hrg hP (by rw [hgj]; exact H') ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ hs
  · rwa [hgj] at this
  · rw [hgj] at h0
    exact (hal.2.1.resolve_right fun h ↦ h.1 h0).2.2
  · rw [hgj] at h0 ⊢
    exact (hal.2.1.resolve_left fun h ↦ h0 h.1).2.2.1 3 (by decide) (by omega)

/-- **The return.** -/
theorem AtS.exit (C : Ctx rt S fsz rsz σ0 ro m0) (hA : AtS k rt S fsz rsz σ0 m0 A bl P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk fsz A.toCut Sy (.var 16) lim = true) (hl : limsOk fsz rsz A lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ∃ σ, Held rt S rsz σ0 m0 (bl g) σ st.data ∧
      Held rt S rsz σ0 m0 (bl g) σ st'.data ∧ P g st.data.dmem ∧
      RtPost rt S σ0 σ (InRange (reg m0 .rdi) rsz) m0 st'.data ∧ NoGift σ0 σ m0 := by
  obtain ⟨h1, h2, h3, -⟩ := At2.exit hA hm hpc hok
  simp only [limsOk, Bool.and_eq_true] at hl
  obtain ⟨σ, H, -, hP⟩ := hA.p
  have hw : writesWithin Sy lim = true := by simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have H' := hA.leaf C hl.1 hl.2 hw hm H
  obtain ⟨p1, p2⟩ := H'.post h3.regs
  exact ⟨h1, h2, σ, H, H', hP, p1, p2⟩

/-- **The entry**, at the cut of the entry `Cut2.entry`. -/
theorem Ctx.atS (C : Ctx rt S fsz rsz σ0 ro m0) {rest : List (Nat × Nat)} {labs : List (Label × Nat)}
    {lw : List Write} {ret : Nat} {rs : List Nat} {bd : List (Sym × Nat)}
    (hreg : RegsOk S rsz σ0 m0 (Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd) (entryG m0 fsz labs) [])
    (hlw : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd).envAt k
        (entryG m0 fsz labs) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval ((Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd).envAt k (entryG m0 fsz labs)
        m0)) i))
    (hbd : ∀ q ∈ bd, (q.1.eval ((Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd).envAt k (entryG m0 fsz labs)
      m0)).toNat < q.2)
    (hbl : bl (entryG m0 fsz labs) = []) (hP : P (entryG m0 fsz labs) m0.dmem) :
    AtS k rt S fsz rsz σ0 m0 (Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd) bl P (entryG m0 fsz labs)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have hrB : rsOk fsz rsz (Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd) = true := by
    simp [rsOk, Cut2.entry, Cut.entry]
  have h17 : entryG m0 fsz labs 17 = base fsz m0 := entryG_low (by decide)
  have h5 : entryG m0 fsz labs 5 = reg m0 .rdi := (entryG_low (by decide)).trans (fixedG_reg m0 fsz .rdi)
  have hf := fresh_of (fsz := fsz) C hrB h17 h5 C.held hreg le_rfl
  have h01 : ∀ r b n, ((Cut2.entry fsz ((5, rsz) :: rest) labs lw ret rs bd).regions (entryG m0 fsz labs))[r]? =
      some (b, n) → r < 2 → (r = 0 ∧ b = base fsz m0 ∧ n = fsz + 8) ∨ (r = 1 ∧ b = reg m0 .rdi ∧ n = rsz) :=
    fun r b n hb h2 ↦ by
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rw [rs_get (q := (17, fsz + 8)) rfl, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inl ⟨rfl, hb.1 ▸ h17, hb.2.symm⟩
    · rw [rs_get (q := (5, rsz)) rfl, Option.some.injEq, Prod.mk.injEq] at hb
      exact .inr ⟨rfl, hb.1 ▸ h5, hb.2.symm⟩
  have hfr : ∀ i < fsz + 8, scratchRet m0 S (base fsz m0 + BitVec.ofNat 64 i) ∧
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) (base fsz m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := inRange_base (a := base fsz m0) hi
    rw [inRange_num s4 (by omega)] at this
    rw [scratchRet_iff s1 s2, inRange_num (toNat_sub_of_le s1) (by omega)]
    omega
  have hap01 : Apart (base fsz m0) (fsz + 8) (reg m0 .rdi) rsz := by
    refine LayoutTables.apart_of_sep (Q := scratchRet m0 S) (by omega) C.rpos (fun i hi ↦ (hfr i hi).1) fun i hi ↦
      C.off_stack C.res.1 (inRange_base hi)
  have hsym : ∀ {a b : BitVec 64} {n l : Nat}, Apart a n b l → Apart b l a n := fun h ↦ by
    unfold Apart at h ⊢; omega
  refine At2.toRel (At2.entry2b ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r2 b b2 n n2 hr hne h h' ↦ ?_⟩ hlw
    (fun r b n h i hi ↦ ?_) hbd ⟨σ0, by rw [hbl]; exact C.held, by rw [hbl]; exact hreg, hP⟩)
  · by_cases h2 : r < 2
    · rcases h01 r b n h h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · show (base fsz m0).toNat + (fsz + 8) ≤ 2 ^ 64
        omega
      · exact C.res.1.1
    · exact (hreg r (by omega) b n h).2.1
  · by_cases h2 : r < 2
    · rcases h01 r b n h h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact (C.stack_byte (hfr i hi).1).1
      · exact C.map i hi
    · exact (hf r (by omega) b n h).1 i hi
  · by_cases h2 : r < 2
    · by_cases h3 : r2 < 2
      · rcases h01 r b n h h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases h01 r2 b2 n2 h' h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact absurd rfl hne | exact hap01 | exact hsym hap01
      · exact hsym ((hf r2 (by omega) b2 n2 h').2.2.1 r b n hne h (.inr hr))
    · exact (hf r (by omega) b n h).2.2.1 r2 b2 n2 (Ne.symm hne) h' (.inl hr)
  · by_cases h2 : r < 2
    · rcases h01 r b n h h2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact fun h' ↦ h'.elim (C.stack_byte (hfr i hi).1).2.1 (hfr i hi).2
      · refine fun h' ↦ h'.elim (C.res_byte (inRange_base hi)).2.1 fun h' ↦ ?_
        refine C.off_stack C.res.1 (inRange_base hi) ?_
        rw [inRange_num (toNat_sub_of_le s1) (by omega)] at h'
        rw [scratchRet_iff s1 s2]
        omega
    · exact (hf r (by omega) b n h).2.2.2.1 (by simp [Cut2.entry]) i hi

end

#guard_axioms AtS.edge
#guard_axioms AtS.call
#guard_axioms AtS.malloc
#guard_axioms AtS.exit
#guard_axioms Ctx.atS

end ProverAsm.Bus.X64.Sret
