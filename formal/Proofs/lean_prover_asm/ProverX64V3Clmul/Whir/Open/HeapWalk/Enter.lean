module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps

/-!
# The walk of a function that allocates: its entry

- `Fx.of`: a call that reads GOT slots and the regions `rds` of its caller, and writes the regions `wrs`. `Fx.of_ok`: what its precondition gives.
- `HAt.enter`: the entry is at the entry's cut.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit.X64 (Regions InRegions OffStack)

@[expose] public section

/-- **A call that reads the GOT slots of `gots` and the regions `rds`**, and writes the regions `wrs`. -/
def Fx.of [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S F : Nat) (gots : List Label) (rds wrs : List (BitVec 64 × Nat)) : Fx where
  rt := rt
  σ0 := σ
  m0 := m
  S := S
  F := F
  Rd q := (∃ l ∈ gots, InRange (gotAddr l) 8 q) ∨ InRegions rds q
  Wr := InRegions wrs

/-- The ghosts of an entry: the caller's registers, the return address, the frame, and `G` from `18` on. -/
def g0 (x : Fx) (G : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 18 then fixedG x.m0 x.F j else G j

/-- The entry's registers, RSP at the frame's end. -/
def entryRegs (F : Nat) (l : List (Reg64 × Sym)) : Bool := l.all fun p ↦ if p.1 = .rsp then p.2 == .ptr 0 F else p.2 == .var p.1.idx

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {m : MachineData} {S F : Nat} {gots : List Label} {rds wrs : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- Two ranges apart have no byte in common. -/
theorem apart_not {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k) (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

/-- A byte of a region of the caller's. -/
theorem region_off {rs : List (BitVec 64 × Nat)} (hst : StackOk m S) (hR : Regions σ m S rs) (hm : ∀ r ∈ rs, Mapped m.dmem r.1 r.2) {q : BitVec 64} (hq : InRegions rs q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨h1, h2, h3⟩ := hR.1 r hr
  have hw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [ChunkWalk.toNat_sub hst.1]
    have := hst.1; have := hst.2.1
    omega
  refine ⟨?_, ?_, fun hs ↦ apart_not h1.2 h1.1 hw hq hs, fun l hl i hi e ↦ h3 l hl i hi (e ▸ hq)⟩ <;> obtain ⟨i, hi, rfl⟩ := exists_off hq
  · exact hm r hr i hi
  · exact h2 i hi

/-- **What the precondition gives.** -/
theorem Fx.of_ok (hrt : RtPre rt S σ m) (hr : CallRule m) (hF : F ≤ S) (hF16 : F % 16 = 0) (hg : ∀ l ∈ gots, l ∈ runtimeSyms) (hR : Regions σ m S (rds ++ wrs))
    (hm : ∀ r ∈ rds ++ wrs, Mapped m.dmem r.1 r.2) : Ok (Fx.of rt σ m S F gots rds wrs) := by
  have hoff := fun q hq ↦ region_off (q := q) hrt.1 hR hm hq
  have hno : ∀ {q}, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ HeapBase σ m [] q := fun hs ho hb ↦ by
    rcases hb with hb | hb | ⟨_, hb, -⟩
    · exact ho hb
    · rw [Option.isNone_iff_eq_none.mp hb] at hs; cases hs
    · cases hb
  have hinl : ∀ {q}, InRegions rds q → InRegions (rds ++ wrs) q := fun ⟨r, h, h'⟩ ↦ ⟨r, List.mem_append_left _ h, h'⟩
  have hinr : ∀ {q}, InRegions wrs q → InRegions (rds ++ wrs) q := fun ⟨r, h, h'⟩ ↦ ⟨r, List.mem_append_right _ h, h'⟩
  refine ⟨hrt.1, hF, hr.1, hF16, fun q hq ↦ ?_, fun q hq ↦ (hoff q (hinr hq)).2.2.1, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · obtain ⟨i, hi, e⟩ := exists_off (b := (rspOf m - BitVec.ofNat 64 S, S + 8)) hq
      exact ⟨hno (by rw [e]; exact hrt.1.2.2 i hi) (hrt.2.2.2.1 q hq), fun l hl i hi e ↦ hrt.2.2.2.2.2 l hl i hi (e ▸ hq)⟩
    · obtain ⟨h1, h2, -, h4⟩ := hoff q (hinr hq)
      exact ⟨hno h1 h2, h4⟩
  · rcases hq with ⟨l, hl, hq⟩ | hq
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (gotAddr l, 8)) hq
      obtain ⟨h1, h2, h3⟩ := hrt.2.2.2.2.1.1 l (hg l hl)
      refine ⟨hno (h1.1 i hi) (h3 i hi), fun hs ↦ hs.elim (hrt.2.2.2.2.2 l (hg l hl) i hi) fun hs ↦ (hoff _ (hinr hs)).2.2.2 l (hg l hl) i hi rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := hoff q (hinl hq)
      refine ⟨hno h1 h2, fun hs ↦ hs.elim h3 fun ⟨r', hr', hq'⟩ ↦ ?_⟩
      obtain ⟨r, hr, hq⟩ := hq
      exact apart_not ((List.pairwise_append.mp hR.2).2.2 r hr r' hr') (hR.1 r (List.mem_append_left _ hr)).1.1 (hR.1 r' (List.mem_append_right _ hr')).1.1 hq hq'

/-- A GOT slot is read only. -/
theorem Fx.of_got (hrt : RtPre rt S σ m) {l : Label} (hl : l ∈ gots) (hg : l ∈ runtimeSyms) : In (Fx.of rt σ m S F gots rds wrs).Rd (gotAddr l) 8 :=
  ⟨(hrt.2.2.2.2.1.1 l hg).2.1, by decide, fun _ hi ↦ .inl ⟨l, hl, inRange_lt hi⟩⟩

/-- A GOT slot holds its function's address. -/
theorem got_byte (hrt : RtPre rt S σ m) {l : Label} (hg : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = some (NativeRustcX64.Sym.byteOf (Kraken.Labels.label! l).toBitVec i) :=
  ChunkWalk.byte_of_word (hrt.2.2.2.2.1.1 l hg).1 rfl hi

/-- A whole region of the caller's. -/
theorem in_region {rs : List (BitVec 64 × Nat)} (hR : Regions σ m S rs) {r : BitVec 64 × Nat} (hr : r ∈ rs) (h0 : 0 < r.2) : In (InRegions rs) r.1 r.2 :=
  ⟨(hR.1 r hr).1.1, h0, fun _ hi ↦ ⟨r, hr, inRange_lt hi⟩⟩

end

/-- The word of a cut that is a GOT slot. -/
theorem got_word [Host] {rt : Runtime} {σ : RtState} {m : MachineData} {S k : Nat} (hrt : RtPre rt S σ m) {l : Label} (hg : l ∈ runtimeSyms) {A : Cut2} {g : Nat → BitVec 64} {r n : Nat}
    (hb : (A.regions g)[r]? = some (gotAddr l, n)) : ∀ i < 8, m.dmem.get? ((A.envAt k g m).base r + BitVec.ofNat 64 (0 + i)) =
      some (NativeRustcX64.Sym.byteOf ((Sym.label l).eval (A.envAt k g m)) i) := fun i hi ↦ by
  rw [show (A.envAt k g m).base r = gotAddr l from Env.base_eq hb, Nat.zero_add]
  exact got_byte hrt hg hi

theorem g0_fixed (x : Fx) (G : Nat → BitVec 64) : Fixed x.m0 x.F (g0 x G) :=
  ⟨fun r ↦ by rw [g0, ite_eq_left (by cases r <;> decide)]; exact fixedG_reg _ _ r, rfl, BitVec.sub_add_cancel _ _⟩

/-- **The entry is at the entry's cut.** -/
theorem HAt.enter [Host] {x : Fx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {G : Nat → BitVec 64} (hx : Ok x) (hp : Hp x x.gv x.m0)
    (hR : Regs x A x.gv (g0 x G)) (hi : A.i = 0) (hv : A.vregs = []) (hr : entryRegs x.F A.regs = true)
    (hw : ∀ w ∈ A.words, w = ⟨0, x.F, 8, .var 16⟩ ∨ ∀ i < w.n, x.m0.dmem.get? ((A.envAt k (g0 x G) x.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k (g0 x G) x.m0)) i))
    (hl : ∀ p ∈ A.labels, (A.envAt k (g0 x G) x.m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec) (ha : AliasOk k A (g0 x G) x.m0) (hP : P (g0 x G) x.m0) :
    HAt x k A x.gv P (g0 x G) ⟨x.m0, Host.addrOf k⟩ := by
  have hf := g0_fixed x G
  have hb0 : (A.envAt k (g0 x G) x.m0).regions[0]? = some (g0 x G 17, x.F + 8) := by show (A.regions _)[0]? = _; rw [Cut.regions_get, hR.fr]; rfl
  refine .start hx hf hp hR (by rw [hi]; rfl) hv (fun p hp ↦ ?_) (fun w hw' i hi ↦ ?_) hl ha (SameOutside.refl _ _) hP
  · have := List.all_eq_true.mp hr p hp
    obtain ⟨r, y⟩ := p
    by_cases h : r = .rsp
    · subst h
      obtain rfl : y = .ptr 0 x.F := by simpa using this
      exact hf.base.symm.trans (eval_ptr hb0 x.F).symm
    · obtain rfl : y = .var r.idx := by simpa [h] using this
      exact (hf.regs r).symm
  · rcases hw w hw' with rfl | hw
    · show x.m0.dmem.get? ((A.envAt k (g0 x G) x.m0).base 0 + BitVec.ofNat 64 (x.F + i)) = some (NativeRustcX64.Sym.byteOf (g0 x G 16) i)
      rw [Env.base_eq hb0, BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hx.stk.2.2 (x.S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact hw i hi

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
