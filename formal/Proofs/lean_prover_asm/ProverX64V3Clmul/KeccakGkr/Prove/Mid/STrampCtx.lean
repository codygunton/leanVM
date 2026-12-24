module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampWalks
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.STrampModel
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampEntry
public import ProverAsm.Witness.X64.Tramp.RtTrack

/-!
# `step_sums`' sums trampoline: a claim and its entry (x86-64)

A claim of the sums job (`Cx`): the entry state, the runtime (its state `σ`, the workers' scratches
`lines` at `tbs`, `off`), the stack, the job's layout `y` and the memory `d0` where the job's
memory (`SumsMem`) holds, which the claim's memory equals outside the buffer (`SumsInv`), the claim
`c`. `Cx.Ok` is what the claim's precondition gives (`JobSpec`'s).

- `Cx.gE`: the ghosts at the entry: the label regions' bases, the environment's addresses and the
  sizes the code reads (`18` to `26`, `30` to `38`);
- `Cx.regsB`: the regions of every cut over `rsB` (`regions_rsB`), from the cut's ghosts (`VG`);
- `Cx.Out`: the outer memory, the runtime's and the stack below the frame; the regions are apart
  from it (`regsB_out`) and from each other but for read-only pairs (`regsB_wf`);
- `Cx.Buf`: the buffer, the cuts' heap part (the claim's writes);
- `at_entry`: **the claim's entry state is at the entry cut**.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.STramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Tramp (RtNow)
open ProverX64V3Clmul.KeccakGkr.Prove.VTramp (wordAt_byteOf wordAt_ofNat wordAt_lt mapped_from)

@[expose] public section

/-- **A claim of the sums job**: the entry state, the runtime, the stack, the pool's thread count,
the workers' scratches, the job's layout, the claim, and the memory where the job's memory holds. -/
structure Cx where
  m0 : MachineData
  rt : Runtime
  S : Nat
  T : Nat
  tbs : Nat → BitVec 64
  off : Nat
  σ : RtState
  lines : Nat → BitVec 64 × Nat
  y : SumsLayout
  c : Claim
  d0 : DataMem

namespace Cx

variable (x : Cx)

/-- The frame's base, `fsz` bytes below the entry's RSP. -/
abbrev fb : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 fsz

/-- **The outer memory**: the runtime's and the stack below the frame. -/
def Out (a : BitVec 64) : Prop :=
  x.σ.own a ∨ InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - fsz) a

/-- **The buffer**: what the claim writes besides its frame, the cuts' heap part. -/
def Buf (a : BitVec 64) : Prop := InRange x.y.buf (48 * x.y.n) a

/-- The buffer as the cuts' heap part. -/
def BufH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ ↦ x.Buf

variable [Kraken.Labels]

/-- The ghosts at the entry. -/
def gE (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 fsz j else
  match j with
  | 18 => gotAddr "memset"
  | 19 => addrOf permLabel
  | 20 => x.y.pr
  | 21 => x.y.view
  | 22 => x.y.fr
  | 23 => x.y.f
  | 24 => x.y.gv
  | 25 => x.y.fv
  | 26 => x.y.np
  | 30 => x.y.buf
  | 31 => BitVec.ofNat 64 x.y.w
  | 32 => BitVec.ofNat 64 x.y.n
  | 33 => x.y.cp
  | 34 => BitVec.ofNat 64 x.y.committed.size
  | 35 => x.y.gp
  | 36 => BitVec.ofNat 64 x.y.gs.length
  | 37 => x.y.fp
  | 38 => BitVec.ofNat 64 x.y.gs.length
  | _ => 0

/-- The regions of every cut over `rsB`. -/
def regsB : List (BitVec 64 × Nat) :=
  [(x.fb, fsz + 8), (x.y.e, 8), (x.y.pr, 16), (x.y.view, 24), (x.y.fr, 8), (x.y.f, 40),
    (x.y.gv, 24), (x.y.fv, 24), (x.y.np, 8), (gotAddr "memset", 8), (addrOf permLabel, 512)]

/-- **What a claim's precondition gives.** -/
structure Ok : Prop where
  st : StackOk x.m0 x.S
  hS : fsz + 8 ≤ x.S
  rdi : reg x.m0 .rdi = x.y.e
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  claim : ClaimOf x.T x.y.tasks x.c
  mem : SumsMem x.y x.d0
  kept0 : Kept x.d0 x.m0.dmem
  same0 : SameOutside x.d0 x.m0.dmem x.Buf
  bufR : ∀ p, x.Buf p → ¬ SumsR x.y p
  J : ∀ p, scratchRet x.m0 x.S p → ¬ SumsJ x.y p
  rtAt : RtAt x.rt x.σ x.m0.dmem
  tls : TlsScratch x.σ x.T x.tbs x.off x.lines x.m0.dmem
  offRt : ∀ p, SumsJ x.y p ∨ scratchRet x.m0 x.S p → OffRt x.σ x.T x.tbs x.off x.lines p
  df : x.m0.df = false

end Cx

/-- **The ghosts every cut keeps**: the label regions' bases, the environment's addresses and the
sizes (`18` to `26`, `30` to `38`), as at the entry. -/
def VG [Kraken.Labels] (x : Cx) (g : Nat → BitVec 64) : Prop :=
  ∀ j, 18 ≤ j → j ≤ 38 → (j ≤ 26 ∨ 30 ≤ j) → g j = x.gE j

/-- What every cut knows past the entry's: the kept ghosts, the direction flag, the runtime, and
the hole left alone since the entry (`HoleKept`: the claim writes only data memory). -/
def PB [Kraken.Labels] (x : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  VG x g ∧ d.df = false ∧
    (RtNow x.rt x.T x.tbs x.off x.lines x.σ x.m0 [] d.dmem ∧ HoleKept x.m0 d)

end

/-! ## The regions -/

public section

/-- `n` bytes then `m` bytes: `n + m` bytes of data memory. -/
theorem mapped_cat {d : DataMem} {a : BitVec 64} {n m : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) m) : Mapped d a (n + m) := fun i hi ↦ by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [add_add, show n + (i - n) = i by omega] at this

theorem mapped2 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8) :
    Mapped d a 16 :=
  mapped_cat h0 h1

theorem mapped3 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8)
    (h2 : Mapped d (a + 16#64) 8) : Mapped d a 24 :=
  mapped_cat (mapped2 h0 h1) h2

theorem mapped5 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8)
    (h2 : Mapped d (a + 16#64) 8) (h3 : Mapped d (a + 24#64) 8) (h4 : Mapped d (a + 32#64) 8) :
    Mapped d a 40 :=
  mapped_cat (mapped_cat (mapped3 h0 h1 h2) h3) h4

/-- The stack below the frame is the claim's. -/
theorem Cx.below_scratch {x : Cx} {p : BitVec 64}
    (hp : InRange (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S - fsz) p) : scratchRet x.m0 x.S p := by
  unfold scratchRet InRange at *
  omega

variable [Kraken.Labels]

/-- A byte of the permutation table is one the job reads. -/
theorem permR {y : SumsLayout} {i : Nat} (hi : i < 512) :
    SumsR y (addrOf permLabel + BitVec.ofNat 64 i) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    (inRange_of_lt _ hi))))))))))))))

namespace Cx

variable {x : Cx}

theorem vG_gE : VG x x.gE := fun _ _ _ _ ↦ rfl

theorem gE_low {j : Nat} (hj : j < 18) : x.gE j = fixedG x.m0 fsz j := by
  simp only [gE, hj, ↓reduceIte]

theorem fixed_gE : Fixed x.m0 fsz x.gE :=
  ⟨fun r ↦ (gE_low (by cases r <;> decide)).trans (fixedG_reg x.m0 fsz r),
    (gE_low (by decide)).trans (by simp [fixedG]),
    by rw [gE_low (by decide)]; simp [fixedG]⟩

/-- **The regions of a cut over `rsB`** with the claim's ghosts. -/
theorem regions_rsB {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} (hf : Fixed x.m0 fsz g)
    (hv : VG x g) (hdi : reg x.m0 .rdi = x.y.e) : c.regions g = x.regsB := by
  have h17 : g 17 = x.fb := hf.base_eq
  have h5 : g 5 = x.y.e := (hf.regs .rdi).trans hdi
  simp only [Cut.regions, hrs, rsB, restRs, List.cons_append, List.nil_append, List.map_cons,
    List.map_nil, h17, h5, hv 18 (by decide) (by decide) (by decide),
    hv 19 (by decide) (by decide) (by decide), hv 20 (by decide) (by decide) (by decide),
    hv 21 (by decide) (by decide) (by decide), hv 22 (by decide) (by decide) (by decide),
    hv 23 (by decide) (by decide) (by decide), hv 24 (by decide) (by decide) (by decide),
    hv 25 (by decide) (by decide) (by decide), hv 26 (by decide) (by decide) (by decide)]
  rfl

/-- **The regions**: the frame, `memset`'s GOT slot, or bytes the job reads. -/
theorem regsB_get {r : Nat} {b : BitVec 64} {n : Nat} (h : x.regsB[r]? = some (b, n)) :
    (r = 0 ∧ b = x.fb ∧ n = fsz + 8) ∨ (r = 9 ∧ b = gotAddr "memset" ∧ n = 8) ∨
      (r ≠ 0 ∧ r ≠ 9 ∧ 0 < n ∧ ∀ i < n, SumsR x.y (b + BitVec.ofNat 64 i)) := by
  match r, h with
  | 0, h => cases h; exact .inl ⟨rfl, rfl, rfl⟩
  | 1, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inl (inRange_of_lt _ hi)⟩)
  | 2, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inl (inRange_of_lt _ hi))⟩)
  | 3, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))⟩)
  | 4, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inl (inRange_of_lt _ hi)))⟩)
  | 5, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inl (inRange_of_lt _ hi))))⟩)
  | 6, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))⟩)
  | 7, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))))))⟩)
  | 8, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))⟩)
  | 9, h => cases h; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
  | 10, h => cases h; exact .inr (.inr ⟨by decide, by decide, by decide, fun i hi ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))))))))))⟩)
  | _ + 11, h => simp [regsB] at h

variable (hx : x.Ok)
include hx

theorem fb_toNat : x.fb.toNat = (rspOf x.m0).toNat - fsz := by
  have h1 := hx.st.1
  have := hx.hS
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [fsz] at *
  omega

theorem fb_add_toNat {i : Nat} (hi : i < fsz + 8) :
    (x.fb + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - fsz + i := by
  have h2 := hx.st.2.1
  have := hx.hS
  have h1 := hx.st.1
  rw [BitVec.toNat_add, fb_toNat hx, BitVec.toNat_ofNat]
  simp only [fsz] at *
  omega

/-- A byte of the frame or the return address is on the claim's stack. -/
theorem frame_scratch {i : Nat} (hi : i < fsz + 8) :
    scratchRet x.m0 x.S (x.fb + BitVec.ofNat 64 i) := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have := hx.hS
  unfold scratchRet InRange
  rw [BitVec.toNat_sub, fb_add_toNat hx hi, BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [fsz] at *
  omega

theorem frame_scratch' {p : BitVec 64} (hp : InRange x.fb (fsz + 8) p) : scratchRet x.m0 x.S p := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  exact frame_scratch hx hj

/-- A byte of the frame is no outer memory. -/
theorem frame_notOut {i : Nat} (hi : i < fsz + 8) : ¬ x.Out (x.fb + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact (hx.offRt _ (.inr (frame_scratch hx hi))).1 h
  · have h1 := hx.st.1
    have h2 := hx.st.2.1
    have := hx.hS
    unfold InRange at h
    rw [BitVec.toNat_sub, fb_add_toNat hx hi, BitVec.toNat_sub, BitVec.toNat_ofNat] at h
    simp only [fsz] at *
    omega

/-- A byte of the job's is no outer memory. -/
theorem job_notOut {p : BitVec 64} (hp : SumsJ x.y p) : ¬ x.Out p := by
  rintro (h | h)
  · exact (hx.offRt p (.inl hp)).1 h
  · exact hx.J p (below_scratch h) hp

/-- A byte of `memset`'s GOT slot is no outer memory and none of the claim's stack. -/
theorem got_notScratch {i : Nat} (hi : i < 8) :
    ¬ scratchRet x.m0 x.S (gotAddr "memset" + BitVec.ofNat 64 i) := fun h ↦
  (hx.offRt _ (.inr h)).2.1 "memset" (by simp [runtimeSyms]) i hi
    (ProverAsm.Witness.X64.Tramp.inRange_one.mpr rfl)

theorem got_notOut {i : Nat} (hi : i < 8) : ¬ x.Out (gotAddr "memset" + BitVec.ofNat 64 i) := by
  rintro (h | h)
  · exact (hx.rtAt.2.2.1 "memset" (by simp [runtimeSyms])).2.2 i hi h
  · exact got_notScratch hx hi (below_scratch h)

/-- **The regions are no outer memory.** -/
theorem regsB_out {r : Nat} {b : BitVec 64} {n : Nat} (h : x.regsB[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬ x.Out (b + BitVec.ofNat 64 i) := by
  rcases regsB_get h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, hR⟩
  · exact frame_notOut hx hi
  · exact got_notOut hx hi
  · exact job_notOut hx (.inl (hR i hi))

/-- A byte the job reads, data memory at `d0`, is data memory at the entry. -/
theorem mapped_d0 {a : BitVec 64} {n : Nat} (h : Mapped x.d0 a n) : Mapped x.m0.dmem a n :=
  fun i hi ↦ hx.kept0 _ (h i hi)

/-- **A constant of the job's memory** holds at the entry, byte by byte. -/
theorem const_m0 {Rd : BitVec 64 → Prop} {l : Label} {n v : Nat} (h : ConstAt Rd x.d0 l n v)
    (hR : ∀ i < n, SumsR x.y (addrOf l + BitVec.ofNat 64 i)) {j : Nat} (hj : j < n) :
    x.m0.dmem.get? (addrOf l + BitVec.ofNat 64 j) = some (UInt8.ofNat (v / 256 ^ j)) := by
  rw [hx.same0 _ fun hb ↦ hx.bufR _ hb (hR j hj)]
  exact h.1.byte hj

/-- **A word of the job's memory** holds at the entry: it is no byte of the buffer. -/
theorem word_m0 {a : BitVec 64} {v : Nat} (h : WordAt x.d0 a 8 v)
    (hR : ∀ i < 8, SumsR x.y (a + BitVec.ofNat 64 i)) : WordAt x.m0.dmem a 8 v :=
  ⟨mapped_d0 hx h.1, by
    rw [← h.2]
    exact ProverAsm.Runtime.wordOf_congr fun i hi ↦ hx.same0 _ fun hb ↦ hx.bufR _ hb (hR i hi)⟩

/-- The regions are data memory and do not wrap around. -/
theorem regsB_ok : AllOf (fun e : BitVec 64 × Nat ↦ Mapped x.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
    x.regsB := by
  have hm := hx.mem
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, mg, mf⟩ := hm.envNw
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have := hx.hS
  have hgot := (hx.rtAt.2.2.1 "memset" (by simp [runtimeSyms]))
  refine ⟨⟨fun i hi' ↦ ?_, ?_⟩, ⟨mapped_d0 hx hm.e.1, n1⟩,
    ⟨mapped_d0 hx (mapped2 hm.pr.1.1 hm.pr.2.1), n2⟩,
    ⟨mapped_d0 hx (mapped3 hm.view.1.1 hm.view.2.1.1 hm.view.2.2.1), n5⟩,
    ⟨mapped_d0 hx hm.fr.1, n3⟩,
    ⟨mapped_d0 hx (mapped5 hm.f.1.1 hm.f.2.1.1 hm.f.2.2.1.1 hm.f.2.2.2.1.1 hm.f.2.2.2.2.1), n4⟩,
    ⟨mapped_d0 hx (mapped3 mg hm.gv.1.1 hm.gv.2.1), n7⟩,
    ⟨mapped_d0 hx (mapped3 mf hm.fv.1.1 hm.fv.2.1), n8⟩,
    ⟨mapped_d0 hx hm.np.1, n6⟩, ⟨hgot.1.1, hgot.2.1⟩,
    ⟨mapped_d0 hx hm.perm.1.1, hm.perm.2.1⟩, trivial⟩
  · have := hx.st.2.2 (x.S - fsz + i) (by simp only [fsz] at *; omega)
    rwa [show rspOf x.m0 - BitVec.ofNat 64 x.S + BitVec.ofNat 64 (x.S - fsz + i) =
      x.fb + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [fb_add_toNat hx hi', BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat]
        simp only [fsz] at *
        omega] at this
  · unfold NoWrap; rw [fb_toNat hx]; simp only [fsz] at *; omega

/-- **The frame is apart from every other region**: theirs are the job's bytes or `memset`'s GOT
slot, off the claim's stack. -/
theorem regsB_apart0 {r : Nat} {b : BitVec 64} {n : Nat} (hr : r ≠ 0)
    (h : x.regsB[r]? = some (b, n)) : Apart x.fb (fsz + 8) b n := by
  have hpos : 0 < n := by
    rcases regsB_get h with ⟨rfl, -, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, h0, -⟩
    · exact absurd rfl hr
    · decide
    · exact h0
  refine apart_of_bytes (by decide) hpos fun i hi hin ↦ ?_
  have hs := frame_scratch' hx hin
  rcases regsB_get h with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, -, -, hR⟩
  · exact hr rfl
  · exact got_notScratch hx hi hs
  · exact hx.J _ hs (.inl (hR i hi))

/-- **An environment over the regions is well formed**, all but the frame read-only. -/
theorem regsB_wf {env : Env} (hreg : env.regions = x.regsB) (hmem : env.mem0 = x.m0.dmem)
    (hro : env.roRegions = roB) : env.WFRo :=
  Env.wf_of_ro (by rw [hreg, hmem]; exact regsB_ok hx)
    fun r r' b b' n n' hr hne h h' ↦ by
      rw [hreg] at h h'
      rw [hro] at hr
      have h0 : r = 0 := by
        have : r < 11 := by
          have := (List.getElem?_eq_some_iff.mp h).1
          simpa [regsB] using this
        simp only [roB, List.mem_cons, List.not_mem_nil, or_false] at hr
        omega
      subst h0
      cases h
      exact regsB_apart0 hx (Ne.symm hne) h'

end Cx

end

/-! ## The entry -/

public section

variable [Host]

namespace Cx

variable {x : Cx} (hx : x.Ok)

omit [Host] in
theorem entry_regs : entry.regs = allRegs.map fun r ↦
    (r, if r == .rsp then .ptr 0 fsz else if r == .rdi then .ptr 1 0 else .var r.idx) := by
  decide

omit [Host] in
/-- The permutation table's bytes: qword `q`'s byte `i` is `stepOf q`'s. -/
theorem perm_byte : ∀ q < 64, ∀ i < 8, UInt8.ofNat (permValue / 256 ^ (8 * q + i)) =
    Sym.byteOf (BitVec.ofNat 64 (ProverAsm.Model.KeccakGkr.stepOf q)) i := by
  decide +kernel

include hx

/-- **The claim's entry state is at the entry cut.** -/
theorem at_entry {k : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P x.gE x.m0) :
    At2 k x.m0 fsz x.Out x.BufH entry P x.gE ⟨x.m0, Host.addrOf k⟩ := by
  have hreg : entry.regions x.gE = x.regsB := regions_rsB rfl fixed_gE vG_gE hx.rdi
  let env := entry.envAt k x.gE x.m0
  have hb : ∀ r, env.base r = ((x.regsB[r]?).map (·.1)).getD 0 := fun r ↦ by
    show ((entry.regions x.gE)[r]?.map (·.1)).getD 0 = _
    rw [hreg]
  have hev : ∀ j, (Sym.var j).eval env = x.gE j := fun _ ↦ rfl
  have hptr : ∀ r, (Sym.ptr r 0).eval env = env.base r := fun r ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hm := hx.mem
  -- A word of the entry cut, from its value's word in memory.
  have key : ∀ w : Write, w.n = 8 →
      WordAt x.m0.dmem (env.base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval env).toNat →
      ∀ i < w.n, x.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval env) i) := fun w hn h i hi ↦ by
    rw [← add_add]; exact wordAt_byteOf h (hn ▸ hi)
  have b0 : env.base 0 = x.fb := by rw [hb]; rfl
  have b1 : env.base 1 = x.y.e := by rw [hb]; rfl
  have b2 : env.base 2 = x.y.pr := by rw [hb]; rfl
  have b3 : env.base 3 = x.y.view := by rw [hb]; rfl
  have b4 : env.base 4 = x.y.fr := by rw [hb]; rfl
  have b5 : env.base 5 = x.y.f := by rw [hb]; rfl
  have b6 : env.base 6 = x.y.gv := by rw [hb]; rfl
  have b7 : env.base 7 = x.y.fv := by rw [hb]; rfl
  have b8 : env.base 8 = x.y.np := by rw [hb]; rfl
  have b9 : env.base 9 = gotAddr "memset" := by rw [hb]; rfl
  have b10 : env.base 10 = addrOf permLabel := by rw [hb]; rfl
  -- The job's words, at the entry.
  have w0 : ∀ {a : BitVec 64} {v n : Nat}, WordAt x.d0 a 8 v →
      (∀ i < n, SumsR x.y (a + BitVec.ofNat 64 i)) → 8 ≤ n →
      WordAt x.m0.dmem (a + BitVec.ofNat 64 0) 8 v := fun h hR hn ↦ by
    rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero]
    exact word_m0 hx h fun i hi ↦ hR i (by omega)
  have wo : ∀ {a : BitVec 64} {v o n : Nat}, WordAt x.d0 (a + BitVec.ofNat 64 o) 8 v →
      (∀ i < n, SumsR x.y (a + BitVec.ofNat 64 i)) → o + 8 ≤ n →
      WordAt x.m0.dmem (a + BitVec.ofNat 64 o) 8 v := fun h hR hn ↦
    word_m0 hx h fun i hi ↦ by rw [add_add]; exact hR _ (by omega)
  have p2 : (Sym.ptr 2 0).eval env = x.y.pr := by rw [hptr, b2]
  have p3 : (Sym.ptr 3 0).eval env = x.y.view := by rw [hptr, b3]
  have p4 : (Sym.ptr 4 0).eval env = x.y.fr := by rw [hptr, b4]
  have p5 : (Sym.ptr 5 0).eval env = x.y.f := by rw [hptr, b5]
  have p6 : (Sym.ptr 6 0).eval env = x.y.gv := by rw [hptr, b6]
  have p7 : (Sym.ptr 7 0).eval env = x.y.fv := by rw [hptr, b7]
  have p8 : (Sym.ptr 8 0).eval env = x.y.np := by rw [hptr, b8]
  have rE : ∀ i < 8, SumsR x.y (x.y.e + BitVec.ofNat 64 i) := fun i hi ↦ .inl (inRange_of_lt _ hi)
  have rPr : ∀ i < 16, SumsR x.y (x.y.pr + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_of_lt _ hi))
  have rFr : ∀ i < 8, SumsR x.y (x.y.fr + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inl (inRange_of_lt _ hi)))
  have rF : ∀ i < 40, SumsR x.y (x.y.f + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inl (inRange_of_lt _ hi))))
  have rV : ∀ i < 24, SumsR x.y (x.y.view + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))
  have rNp : ∀ i < 8, SumsR x.y (x.y.np + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))
  have rGv : ∀ i < 24, SumsR x.y (x.y.gv + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))
  have rFv : ∀ i < 24, SumsR x.y (x.y.fv + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi))))))))))
  refine
    { pc := rfl
      fixed := fixed_gE
      wf := regsB_wf hx hreg rfl rfl
      m := Cut2.match_of (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_)
        (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
      kept := fun _ h ↦ h
      frame := fun _ _ ↦ rfl
      outer := fun r b n h _ i hi ↦ regsB_out hx (hreg ▸ h) hi
      born := fun r hr ↦ by cases hr
      p := hP }
  · -- The registers: RSP the frame's top, RDI the environment, the others their ghosts.
    rw [entry_regs] at hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    by_cases hsp : r = .rsp
    · subst hsp
      show rspOf x.m0 = env.base 0 + BitVec.ofInt 64 (fsz : Int)
      rw [b0, show BitVec.ofInt 64 (fsz : Int) = BitVec.ofNat 64 fsz from rfl]
      exact (BitVec.sub_add_cancel _ _).symm
    by_cases hdi : r = .rdi
    · subst hdi
      show reg x.m0 .rdi = (Sym.ptr 1 0).eval env
      rw [hptr, b1, hx.rdi]
    simp only [show (r == Reg64.rsp) = false by cases r <;> first | rfl | exact absurd rfl hsp,
      show (r == Reg64.rdi) = false by cases r <;> first | rfl | exact absurd rfl hdi,
      Bool.false_eq_true, ite_false]
    show x.m0.regs.get64 r = x.gE r.idx
    rw [gE_low (by cases r <;> decide)]
    exact (fixedG_reg x.m0 fsz r).symm
  · -- The words: the return address, the chain, `memset`'s address, the permutation table.
    simp only [entry, Cut2.entry, List.mem_cons] at hw
    rcases hw with rfl | hw
    · intro i hi
      have hmr : Mapped x.m0.dmem (rspOf x.m0) 8 := by
        have := mapped_from hx.st.2.2 (o := x.S) (m := 8) (by omega)
        rwa [BitVec.sub_add_cancel] at this
      show x.m0.dmem.get? (env.base 0 + BitVec.ofNat 64 (fsz + i)) = some (Sym.byteOf (x.gE 16) i)
      rw [b0, ← add_add, show x.fb + BitVec.ofNat 64 fsz = rspOf x.m0 from BitVec.sub_add_cancel _ _,
        show x.gE 16 = word x.m0.dmem (rspOf x.m0) from rfl]
      exact get?_of_word hmr hi
    simp only [readWords, chainWords, labWords, List.cons_append, List.nil_append,
      List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | hw
    all_goals try (refine key _ rfl ?_; dsimp only)
    · rw [b1, p2]; exact w0 hm.e rE le_rfl
    · rw [b2, p4]; exact w0 hm.pr.1 rPr (by decide)
    · rw [b2, p3]; exact wo hm.pr.2 rPr (by decide)
    · rw [b3]; exact w0 hm.view.1 rV (by decide)
    · rw [b3]; exact wo (wordAt_ofNat hm.view.2.1) rV (by decide)
    · rw [b3]; exact wo (wordAt_ofNat hm.view.2.2) rV (by decide)
    · rw [b4, p5]; exact w0 hm.fr rFr le_rfl
    · rw [b5, p6]; exact w0 hm.f.1 rF (by decide)
    · rw [b5, p7]; exact wo hm.f.2.1 rF (by decide)
    · rw [b5]; exact wo hm.f.2.2.1 rF (by decide)
    · rw [b5]; exact wo (wordAt_ofNat hm.f.2.2.2.1) rF (by decide)
    · rw [b5, p8]; exact wo hm.f.2.2.2.2 rF (by decide)
    · rw [b6]; exact wo hm.gv.1 rGv (by decide)
    · rw [b6]; exact wo (wordAt_ofNat hm.gv.2) rGv (by decide)
    · rw [b7]; exact wo hm.fv.1 rFv (by decide)
    · rw [b7]; exact wo (wordAt_ofNat hm.fv.2) rFv (by decide)
    · rw [b8]; exact w0 (wordAt_ofNat hm.np) rNp le_rfl
    · -- `memset`'s address, in its GOT slot.
      have hg := (hx.rtAt.2.2.1 "memset" (by simp [runtimeSyms])).1
      rw [b9, show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero]
      exact hg
    · -- The permutation table: qword `q` is `stepOf q`.
      simp only [permWords, List.mem_map, List.mem_range] at hw
      obtain ⟨q, hq, rfl⟩ := hw
      intro i hi
      have hi8 : i < 8 := hi
      show x.m0.dmem.get? (env.base 10 + BitVec.ofNat 64 (8 * q + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 (ProverAsm.Model.KeccakGkr.stepOf q)) i)
      rw [b10, const_m0 hx hm.perm (fun j hj ↦ permR hj) (by omega), perm_byte q hq i hi8]
  · -- The label regions: `memset`'s GOT slot (region `9`), the permutation table (`10`).
    have hl : entry.labels = [(msGot, 9), (permLabel, 10)] := rfl
    rw [hl] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show env.base 9 = _; rw [b9]; rfl
    · show env.base 10 = _; rw [b10]; rfl

end Cx

end

end ProverX64V3Clmul.KeccakGkr.Prove.STramp
