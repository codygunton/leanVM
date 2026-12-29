module

public import ProverAsm.Whir.X64.PcsOpen.Claim
import all ProverAsm.Whir.X64.PcsOpen.Edges

/-!
# `pcs::open`: the copy of the claims

From cut 198 to cut 221. The code copies each claim with its point: an
empty point gets the dangling pointer 8, another a block of its size (`from_c198`, `to_c216`, `from_c216`).
    `claims_loop`
is the loop.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The size of a point's copy, as the code computes it from the length `v`. -/
def sz24 (v : Sym) : Sym :=
  .bin .add .W64 (.bin .mul .W64 v (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 v (.lit 8)) (.lit 2))

theorem sz24_eval [Kraken.Labels] {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) :
    (sz24 v).eval env = BitVec.ofNat 64 (24 * n) := by
  show BinOp.add.apply .W64 (BinOp.mul.apply .W64 (v.eval env) (BitVec.ofNat 64 8))
    (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (v.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h]
  exact mul24 n

theorem rdi198 : w198.S1.reg .rdi = some (sz24 (.load 6 16 8)) := by decide +kernel

theorem rbx198 : rv w198.S1 .rbx = sz24 (.load 6 16 8) := by decide +kernel

theorem rdi123 : w123.S2.reg .rdi =
    some (.bin .mul .W64 (.bin .add .W64 (.var 8) (.lit 1)) (.lit 56)) := by decide +kernel

theorem r15_123 : rv w123.S2 .r15 = .bin .add .W64 (.var 8) (.lit 1) := by decide +kernel

/-- `malloc`'s result `p` for `n` bytes, with the blocks `new` before. -/
def Got [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (p : BitVec 64) (n : Nat)
    (new : List (BitVec 64 × Nat)) (txt : List (BitVec 64 × List UInt8)) (d : MachineData) : Prop :=
  p = 0 ∧ HeapAt rt S σ0 m0 [] new txt d ∨
    p ≠ 0 ∧ p.toNat % 8 = 0 ∧ HeapAt rt S σ0 m0 [] ((p, n) :: new) txt d

section
variable [Host] {rt : Runtime} {S Sg : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k : Nat}
  {Stp : MachineState → Prop}

/-- The claims, as the opening reads them. -/
abbrev pts (a : PcsOpenArgs) : List StackPoint := a.rest.map (pointOf a.μ)

/-- The copies `qs` are those of the first `i` claims. -/
def Copied (a : PcsOpenArgs) (qs : List Copy) (i : Nat) : Prop :=
  qs.length = i ∧ qs.map (·.2) = ((pts a).take i).reverse ∧ ∀ q ∈ qs, q.1 ≠ 0 ∧ q.1.toNat % 8 = 0

omit [Host] in
theorem Copied.succ {qs : List Copy} {i : Nat} (h : Copied a qs i) (hi : i < a.rest.length) {q : Copy}
    (hq : q.2 = pointOf a.μ a.rest[i]) (h0 : q.1 ≠ 0) (h8 : q.1.toNat % 8 = 0) : Copied a (q :: qs) (i + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hi' : i < (pts a).length := by rw [List.length_map]; exact hi
  refine ⟨by rw [List.length_cons, h1], ?_, fun x hx => ?_⟩
  · rw [List.map_cons, h2, List.take_succ_eq_append_getElem hi', List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.getElem_map, hq]
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h0, h8⟩
    · exact h3 x hx

/-- The ghosts of the loop at claim `i`. -/
structure LoopAt (a : PcsOpenArgs) (i : Nat) (g : Nat → BitVec 64) : Prop where
  cnt : g 51 = BitVec.ofNat 64 (56 * i + 32)
  idx : g 52 = BitVec.ofNat 64 i
  src : g 53 = off a.claims (56 * i)
  dst : g 54 = off (g 45) (56 * i)

/-- The facts at the loop's head. -/
def Q198 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Conf a m0 g ∧ LoopAt a i g ∧ ∃ qs, Copied a qs i ∧ HeapAt rt S σ0 m0 [] (Bl a g qs) (Tx a g qs) d

/-- The ghosts of a point that is not empty. -/
structure PtAt (a : PcsOpenArgs) (i : Nat) (hi : i < a.rest.length) (g : Nat → BitVec 64) : Prop where
  pos : (pointOf a.μ a.rest[i]).lowPoint.length ≠ 0
  size : g 56 = BitVec.ofNat 64 (24 * (pointOf a.μ a.rest[i]).lowPoint.length)
  buf : a.claimPtrs[i]? = some (g 57)
  len : g 58 = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).lowPoint.length
  offs : g 59 = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).offset

/-- The facts at 209. -/
def Q209 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat)
    (hi : i < a.rest.length) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Conf a m0 g ∧ LoopAt a i g ∧ PtAt a i hi g ∧ ∃ qs, Copied a qs i ∧
    Got rt S σ0 m0 (g 55) (24 * (pointOf a.μ a.rest[i]).lowPoint.length) (Bl a g qs) (Tx a g qs) d

/-- The facts at 216. -/
def Q216 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (i : Nat)
    (hi : i < a.rest.length) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Conf a m0 g ∧ LoopAt a i g ∧ PtAt a i hi g ∧ g 55 ≠ 0 ∧ (g 55).toNat % 8 = 0 ∧ ∃ qs, Copied a qs i ∧
    HeapAt rt S σ0 m0 [] ((g 55, 24 * (pointOf a.μ a.rest[i]).lowPoint.length) :: Bl a g qs)
      ((g 55, (pointOf a.μ a.rest[i]).lowPoint.flatMap E.toBytes) :: Tx a g qs) d

/-- The facts at 221: all claims are copied. -/
def Q221 (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Conf a m0 g ∧ ∃ qs, Copied a qs a.rest.length ∧ HeapAt rt S σ0 m0 [] (Bl a g qs) (Tx a g qs) d

/-! ## The two regions of the loop -/

/-- The entry's RCX and R8. -/
theorem ghost2 (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} (hf : Fixed m0 336 g) : g 2 = a.claims :=
  (hf.regs .rcx).trans hE.rcx

theorem ghost8 (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} (hf : Fixed m0 336 g) :
    g 8 = BitVec.ofNat 64 a.rest.length := by
  rw [show g 8 = reg m0 .r8 from hf.regs .r8, ← hE.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The claim and its slot as regions 6 and 7.** -/
theorem fresh_loop (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k A P g st) (hcA : cutOk A = true)
    (hg : ∀ j < 21, g' j = g j) {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {d : MachineData}
    (hH : HeapAt rt S σ0 m0 [] new txt d) (hCB : CB a g' ∈ new) {i : Nat} (hi : i < a.rest.length) (hL : LoopAt a i g')
        :
    Fresh2 m0 d (Out a m0) c198 g' 6 := by
  have hcn := claims_noWrap hE
  have e6 : (off a.claims (56 * i)).toNat = a.claims.toNat + 56 * i := toNat_add_ofNat _ _ (by omega)
  have mem : (a.claims, stackClaimBytes * a.rest.length) ∈
      [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
  have b6 : ∀ j < 56, off a.claims (56 * i) + BitVec.ofNat 64 j = off a.claims (56 * i + j) := fun j _ => by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have m6 : ∀ j < 56, InRegions (mineRs a m0) (off a.claims (56 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [b6 j hj]
    exact ⟨(a.claims, stackClaimBytes * a.rest.length), by unfold mineRs; simp, inRange_lt (by
      show _ < 56 * a.rest.length
      omega)⟩
  obtain ⟨hh, hdf, hpw⟩ := id hH
  obtain ⟨τ, h⟩ := hh
  obtain ⟨c1, c2, -⟩ := h.rtAt.2.1.2.2 _ (h.mem_live hCB)
  have c2' : (g' 45).toNat + 56 * (a.rest.length + 1) ≤ 2 ^ 64 := c2
  have e7 : (off (g' 45) (56 * i)).toNat = (g' 45).toNat + 56 * i := toNat_add_ofNat _ _ (by omega)
  have b7 : ∀ j < 56, InRange (CB a g').1 (CB a g').2 (off (g' 45) (56 * i) + BitVec.ofNat 64 j) := fun j hj => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by show _ < 56 * (a.rest.length + 1); omega)
  have o7 : ∀ j < 56, Out a m0 (off (g' 45) (56 * i) + BitVec.ofNat 64 j) := fun j hj =>
    base_out hE hS (fun _ h => no_old h) (h.base _ hCB _ (b7 j hj))
  have h67 : Apart (off (g' 45) (56 * i)) 56 (off a.claims (56 * i)) 56 :=
    ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Out a m0) (by decide) (by decide) o7 fun j hj h' => h' (m6 j hj)
  intro r hr b n hb
  have hr8 : r < 8 := regions_lt hb
  rcases (by omega : r = 6 ∨ r = 7) with rfl | rfl
  · have hb' : (g' 53, 56) = (b, n) := Option.some.inj hb
    rw [hL.src, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun j hj => ?_, by show _ + 56 ≤ _; rw [e6]; omega, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ j hj h' => h' (m6 j hj), fun h' => absurd h' (by decide)⟩
    · rw [b6 j hj, mine_same hE hS (fun _ h => no_old h) hH mem (by show _ < 56 * a.rest.length; omega)]
      exact read_mapped hE mem _ (by show _ < 56 * a.rest.length; omega)
    · have hr2 : r2 < 8 := regions_lt hb2
      have h0 : r2 = 0 ∨ r2 = 7 := by
        rcases hro with h | h
        · exact absurd (by decide : 6 ∈ c198.ro) h
        · have h : r2 ∉ [1, 2, 3, 4, 5, 6] := h
          clear hb2
          interval_cases r2 <;> first | exact .inl rfl | exact .inr rfl | exact absurd (by decide) h
      rcases h0 with rfl | rfl
      · have hb2' : (g' 17, 344) = (b2, n2) := Option.some.inj hb2
        rw [hg 17 (by decide), base17 hA.fixed, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        have hap := frame_apart hE hS (read_facts hE mem).1
        have hap' : (rspOf m0 - BitVec.ofNat 64 336).toNat + 344 ≤ a.claims.toNat ∨
          a.claims.toNat + 56 * a.rest.length ≤ (rspOf m0 - BitVec.ofNat 64 336).toNat := hap
        unfold Apart
        omega
      · have hb2' : (g' 54, 56) = (b2, n2) := Option.some.inj hb2
        rw [hL.dst, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact flip h67
  · have hb' : (g' 54, 56) = (b, n) := Option.some.inj hb
    rw [hL.dst, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun j hj => (h.blk hCB (b7 j hj)).1, by show _ + 56 ≤ _; rw [e7]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
      fun h' => absurd (by decide : 7 ∈ c198.born) h', fun _ j hj => .inl (o7 j hj)⟩
    have hr2 : r2 < 8 := regions_lt hb2
    rcases Nat.lt_or_ge r2 6 with h6 | h6
    · obtain ⟨h1, -, h3⟩ := low_mine hA hcA (by decide +kernel) hg h6 hb2
      exact ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := Out a m0) (by decide) h1 o7 fun j hj h' => h' (h3 j hj)
    · obtain rfl : r2 = 6 := by omega
      have hb2' : (g' 53, 56) = (b2, n2) := Option.some.inj hb2
      rw [hL.src, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact h67

/-- The aliases of the loop's cuts. -/
theorem al_loop {B : Cut2} (hB : B.rs = loopRs) {g : Nat → BitVec 64} {d : MachineData} {i : Nat} (h2 : g 2 = a.claims)
    (hL : LoopAt a i g) : ∀ q ∈ loopAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64
        q.2.2 := by
  have h6 : (B.envAt k g d).base 6 = g 53 := Env.base_eq (n := 56) (by
    show (B.regions g)[6]? = _
    rw [Cut.regions_get, hB]; rfl)
  have h7 : (B.envAt k g d).base 7 = g 54 := Env.base_eq (n := 56) (by
    show (B.regions g)[7]? = _
    rw [Cut.regions_get, hB]; rfl)
  intro q hq
  simp only [loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [eval_mkAdd64, h6]
    show g 2 + g 51 = g 53 + BitVec.ofNat 64 32
    rw [h2, hL.cnt, hL.src, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [eval_mkAdd64, h7]
    show g 45 + g 51 = g 54 + BitVec.ofNat 64 32
    rw [hL.cnt, hL.dst, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem LoopAt.next {i : Nat} {g : Nat → BitVec 64} (h : LoopAt a i g) {g' : Nat → BitVec 64} (h45 : g' 45 = g 45)
    (h1 : g' 51 = g 51 + BitVec.ofNat 64 56) (h2 : g' 52 = g 52 + BitVec.ofNat 64 1)
    (h3 : g' 53 = g 53 + BitVec.ofNat 64 56) (h4 : g' 54 = g 54 + BitVec.ofNat 64 56) : LoopAt a (i + 1) g' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, h.cnt, ← BitVec.ofNat_add]
  · rw [h2, h.idx, ← BitVec.ofNat_add]
  · rw [h3, h.src, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [h4, h.dst, h45, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **After a copy**: a leaf that has written the slot of claim `i` is at the loop's head for the next one, or at the
loop's end. -/
theorem after_copy (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat} (hi : i < a.rest.length)
    (hck : (cutOk A && limOk A [dF, (7, 0, 56)]) = true) (hc : Conf a m0 g) (hL : LoopAt a i g) {qs : List Copy}
    (hq : Copied a qs (i + 1)) (hH : HeapAt rt S σ0 m0 [] (Bl a g qs) (Tx a g qs) st1.data) :
    (i + 1 = a.rest.length → st1.pc = Host.addrOf (k + 221) → edgeOk2 [] A c221 6 Sy [dF, (7, 0, 56)] = true →
        ∃ g', AtC a m0 k c221 (Q221 rt S σ0 a m0) g' st1) ∧
      (i + 1 < a.rest.length → st1.pc = Host.addrOf (k + 198) → edgeOk2 σ198 A c198 6 Sy [dF, (7, 0, 56)] = true →
        ∃ g', AtC a m0 k c198 (Q198 rt S σ0 a m0 (i + 1)) g' st1) := by
  simp only [Bool.and_eq_true] at hck
  refine ⟨fun he hpc hok => ⟨_, next (P' := Q221 rt S σ0 a m0) (B := c221) (σ := []) hE hS hA hm hpc hok
    (by rw [hck.1, hck.2]; decide +kernel) (fresh2_none (Nat.le_refl 6)) (fun q hq => by cases hq)
      ⟨hc.congr fun _ _ => rfl, qs, he ▸ hq, hH⟩⟩, fun hlt hpc hok => ?_⟩
  have hg : ∀ j < 51, gOf σ198 (A.envAt k g st.data) j = g j := fun j hj => gOf_lt (n := 51) (by decide) hj
  have hL' : LoopAt a (i + 1) (gOf σ198 (A.envAt k g st.data)) := hL.next (hg 45 (by decide))
    (eval_mkAdd64 _ _ _) (eval_mkAdd64 _ _ _) (eval_mkAdd64 _ _ _) (eval_mkAdd64 _ _ _)
  have hH' : HeapAt rt S σ0 m0 [] (Bl a (gOf σ198 (A.envAt k g st.data)) qs) (Tx a (gOf σ198 (A.envAt k g st.data)) qs)
      st1.data := by
    rw [Bl_congr hg, Tx_congr hg]
    exact hH
  exact ⟨_, next (P' := Q198 rt S σ0 a m0 (i + 1)) (B := c198) (σ := σ198) hE hS hA hm hpc hok
    (by rw [hck.1, hck.2]; decide +kernel)
    (fresh_loop hE hS hA hck.1 (fun j hj => hg j (by omega)) hH' mem_CB hlt hL')
    (al_loop rfl ((hg 2 (by decide)).trans (ghost2 hE hA.fixed)) hL') ⟨hc.congr hg, hL', qs, hq, hH'⟩⟩

/-! ## One claim -/

/-- The born region of the loop lies in the copies' block. -/
theorem born_loop {A : Cut2} (hr : A.rs = loopRs) (hbn : A.born = [7]) {g : Nat → BitVec 64} {i : Nat}
    (hi : i < a.rest.length) (hL : LoopAt a i g) {new : List (BitVec 64 × Nat)} (hCB : CB a g ∈ new) :
    BornIn A g new := by
  intro r hr' b n hb
  rw [hbn, List.mem_singleton] at hr'
  subst hr'
  rw [Cut.regions_get, hr] at hb
  have hb' : (g 54, 56) = (b, n) := Option.some.inj hb
  rw [hL.dst, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  refine ⟨_, hCB, fun j hj => ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt (by show _ < 56 * (a.rest.length + 1); omega)

/-- The words of claim `i` in region 6. -/
theorem loads6 (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} (hr : A.rs = loopRs) {g : Nat → BitVec 64}
    {d : MachineData} {i : Nat} (hi : i < a.rest.length) (hL : LoopAt a i g) {new : List (BitVec 64 × Nat)}
    {txt : List (BitVec 64 × List UInt8)} (hH : HeapAt rt S σ0 m0 [] new txt d) :
    ∃ p, a.claimPtrs[i]? = some p ∧ p ≠ 0 ∧ EsAt m0.dmem p (pointOf a.μ a.rest[i]).lowPoint ∧
      (A.envAt k g d).load 6 8 8 = p ∧
      (A.envAt k g d).load 6 16 8 = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).lowPoint.length ∧
      (A.envAt k g d).load 6 24 8 = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).offset ∧
      (pointOf a.μ a.rest[i]).offset < 2 ^ 64 ∧ (A.envAt k g d).regions[6]? = some (off a.claims (56 * i), 56) ∧
      BytesAt (A.envAt k g d).mem0 (off (off a.claims (56 * i)) 32) (pointOf a.μ a.rest[i]).value.toBytes := by
  obtain ⟨p, hp, ⟨⟨c, -, h8, h16, -, -, h0, -⟩, hes⟩, h24, hv⟩ := src_claim hE hi
  have hb : (A.envAt k g d).regions[6]? = some (off a.claims (56 * i), 56) := by
    show (A.regions g)[6]? = _
    rw [Cut.regions_get, hr, ← hL.src]
    rfl
  have mem : (a.claims, stackClaimBytes * a.rest.length) ∈
      [(a.committed, committedBytes), (a.stackVec, 24), (a.claims, stackClaimBytes * a.rest.length)] := by simp
  have u : ∀ {o v : Nat}, o + 8 ≤ 56 → UsizeAt m0.dmem (off (off a.claims (56 * i)) o) v →
      (A.envAt k g d).load 6 o 8 = BitVec.ofNat 64 v := fun ho hu => by
    refine load_usize (Env.base_eq hb) ?_
    rw [off_off] at hu ⊢
    exact mine_usize hE hS (fun _ h => no_old h) hH mem (by show _ ≤ 56 * a.rest.length; omega) hu
  refine ⟨p, hp, h0, hes, by rw [u (by decide) h8, BitVec.ofNat_toNat, BitVec.setWidth_eq], u (by decide) h16,
    u (by decide) h24, h24.1, hb, fun j hj => ?_⟩
  have hj' : j < 24 := hj
  rw [← hv j hj]
  show d.dmem.get? (off (off a.claims (56 * i)) 32 + BitVec.ofNat 64 j) = _
  rw [show off (off a.claims (56 * i)) 32 + BitVec.ofNat 64 j = off a.claims (56 * i + 32 + j) by
    rw [off_off, ← off_off _ (56 * i + 32) j]]
  exact mine_same hE hS (fun _ h => no_old h) hH mem (by show _ < 56 * a.rest.length; omega)

/-- **The heap at a leaf that copies claim `i`** as `q`. -/
theorem copy_heap (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k A P g st) (hrs : A.rs = loopRs) (hbn : A.born = [7])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data) {i : Nat} (hi : i < a.rest.length)
    (hck : (writesWithin Sy [dF, (7, 0, 56)] && cutOk A && limOk A [dF, (7, 0, 56)]) = true) {vl vp vo : Sym}
    (hf : slotCk 7 6 32 vl vp vo Sy = true) (hc : Conf a m0 g) (hL : LoopAt a i g) {qs : List Copy}
    (hq : qs.length = i) {p : BitVec 64} {pre : List (BitVec 64 × Nat)} {tx : List (BitVec 64 × List UInt8)}
    (hpre : ptBlk (p, pointOf a.μ a.rest[i]) = pre)
    (htx : (ptBlk (p, pointOf a.μ a.rest[i])).map (fun b => (b.1, (pointOf a.μ a.rest[i]).lowPoint.flatMap E.toBytes)) =
        tx)
    (hH : HeapAt rt S σ0 m0 [] (pre ++ Bl a g qs) (tx ++ Tx a g qs) st.data)
    (hl : vl.eval (A.envAt k g st.data) = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).lowPoint.length)
    (hl64 : (pointOf a.μ a.rest[i]).lowPoint.length < 2 ^ 64) (hp : vp.eval (A.envAt k g st.data) = p)
    (ho : vo.eval (A.envAt k g st.data) = BitVec.ofNat 64 (pointOf a.μ a.rest[i]).offset) :
    HeapAt rt S σ0 m0 [] (Bl a g ((p, pointOf a.μ a.rest[i]) :: qs)) (Tx a g ((p, pointOf a.μ a.rest[i]) :: qs))
      st1.data := by
  obtain ⟨-, -, -, -, -, -, -, ho64, hb6, hv⟩ := loads6 (k := k) hE hS hrs hi hL hH
  have hb7 : (A.regions g)[7]? = some (off (g 45) (56 * i), 56) := by
    rw [Cut.regions_get, hrs, ← hL.dst]
    rfl
  have hCB : CB a g ∈ pre ++ Bl a g qs := List.mem_append_right _ mem_CB
  have hin : TxtIn (off (g 45) (56 * i), clBytes (p, pointOf a.μ a.rest[i])) (CB a g) :=
    ⟨56 * i, rfl, by rw [len_cl]; show _ ≤ 56 * (a.rest.length + 1); omega⟩
  have hoff := loop_off (pre := pre) hc.lad hH (qs := qs) (by omega)
  rw [hq] at hoff
  have hoff2 : ∀ t ∈ tx, ∀ j < t.2.length, ¬InRange (off (g 45) (56 * i)) 56 (t.1 + BitVec.ofNat 64 j) := by
    intro t ht j hj h
    rw [← htx] at ht
    obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp ht
    have hbp : b ∈ pre := hpre ▸ hbm
    have hbe : b = (p, 24 * (pointOf a.μ a.rest[i]).lowPoint.length) := by
      unfold ptBlk at hbm
      split at hbm
      · cases hbm
      · exact List.mem_singleton.mp hbm
    have hap := (List.pairwise_append.mp hH.2.2).2.2 b hbp _ mem_CB
    have hnw : NoWrap (g 45) (56 * (a.rest.length + 1)) := by
      obtain ⟨⟨τ, hh⟩, -, -⟩ := hH
      exact (hh.rtAt.2.1.2.2 _ (hh.mem_live hCB)).2.1
    exact hH.off_apart (List.mem_append_left _ hbp) hCB hap
      (TxtIn.self b _ (by rw [hbe]; exact Nat.le_of_eq (len_Es _))) hj (slot_in (by omega) hnw h).1
  have hby := slot_bytes hm (show (A.envAt k g st.data).regions[7]? = _ from hb7) hb6 hf
    (q := (p, pointOf a.μ a.rest[i])) hl hl64 hp ho ho64 hv
  have h := heap_slot hE hS (fun _ h => no_old h) hA hm hb7 hck (born_loop hrs hbn hi hL hCB) hH
    (fun t ht => (List.mem_append.mp ht).elim (hoff2 t) (hoff t)) ⟨_, hCB, hin⟩ hby
  have e1 : Bl a g ((p, pointOf a.μ a.rest[i]) :: qs) = pre ++ Bl a g qs := by
    unfold Bl ptBlocks
    rw [List.flatMap_cons, hpre, List.append_assoc]
  have e2 : Tx a g ((p, pointOf a.μ a.rest[i]) :: qs) =
      (off (g 45) (56 * i), clBytes (p, pointOf a.μ a.rest[i])) :: (tx ++ Tx a g qs) := by
    unfold Tx
    rw [clTxt, htx, hq]
    simp only [List.cons_append, List.append_assoc]
  rw [e1, e2]
  exact h

omit [Host] in
/-- A point's size does not wrap. -/
theorem point_lt {p : BitVec 64} {xs : List E} {d : DataMem} (h : EsAt d p xs) (h0 : p ≠ 0) : 24 * xs.length < 2 ^
    64 := by
  have h1 : p.toNat + 24 * xs.length ≤ 2 ^ 64 := h.1
  have h2 : p.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
  omega

/-- The next index, as the code compares it. -/
theorem last_iff (hE : Entry rt S σ0 a m0) {g : Nat → BitVec 64} (hf : Fixed m0 336 g) {i : Nat} (hi : i <
    a.rest.length)
    (h : g 52 = BitVec.ofNat 64 i) {b : Bool}
    (hc : CmpOp.eq.apply .W64 (g 8) (BinOp.add.apply .W64 (g 52) (BitVec.ofNat 64 1)) = b) :
    b = true ↔ i + 1 = a.rest.length := by
  have hN := claims_noWrap hE
  rw [eq64 hc, ghost8 hE hf, h, add64, ← BitVec.ofNat_add]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro he
    rw [he]

/-- The state after claim `i`: the loop's end, or its head for the next claim. -/
def Next (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (k i : Nat) (st : MachineState) :
    Prop :=
  (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨
    i + 1 < a.rest.length ∧ ∃ g, AtC a m0 k c198 (Q198 rt S σ0 a m0 (i + 1)) g st

/-- **From the loop's head**: an empty point is copied; for another, `malloc` returns to 209. -/
theorem from_c198 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) {i : Nat} (hi : i < a.rest.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c198 (Q198 rt S σ0 a m0 i) g st) :
    Eventually (step1 Host.exe) (fun st => (Next rt S σ0 a m0 k i st ∨
      ∃ g, AtC a m0 k c209 (Q209 rt S σ0 a m0 i hi) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hL, qs, hq, hH⟩ := hA.p
  obtain ⟨p, hpi, hp0, hes, w8, w16, w24, ho64, -, -⟩ := loads6 (k := k) hE hS (A := c198) rfl hi hL hH
  have h24 := point_lt hes hp0
  have hl64 : (pointOf a.μ a.rest[i]).lowPoint.length < 2 ^ 64 := by omega
  have hz : ∀ {b : Bool}, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 ((c198.envAt k g st.data).load 6 16 8)
      ((c198.envAt k g st.data).load 6 16 8)) (BitVec.ofNat 64 0) = b →
        (b = true ↔ (pointOf a.μ a.rest[i]).lowPoint.length = 0) := fun h => by
    rw [test_zero h, w16]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64] at this
    · intro he
      rw [he]
      rfl
  have empty : ∀ {st1 : MachineState}, Match (c198.envAt k g st.data) w198.S0 st1.data →
      (pointOf a.μ a.rest[i]).lowPoint.length = 0 → Copied a ((8, pointOf a.μ a.rest[i]) :: qs) (i + 1) ∧
        HeapAt rt S σ0 m0 [] (Bl a g ((8, pointOf a.μ a.rest[i]) :: qs)) (Tx a g ((8, pointOf a.μ a.rest[i]) :: qs))
          st1.data := fun hm h0 => by
    have hb : ptBlk (8, pointOf a.μ a.rest[i]) = [] := by unfold ptBlk; rw [ite_eq_left h0]
    exact ⟨hq.succ hi rfl (show (8 : BitVec 64) ≠ 0 by decide) (show (8 : BitVec 64).toNat % 8 = 0 by decide), copy_heap
        hE hS hA rfl rfl hm hi (by decide +kernel)
      (vl := .load 6 16 8) (vp := .lit 8) (vo := .load 6 24 8) (by decide +kernel) hc hL hq.1 (pre := []) (tx := []) hb
      (by rw [hb]; rfl) hH w16 hl64 rfl w24⟩
  refine hA.walk hp w198 ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inl (.inl (.inl ?_))),
    fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inl (.inl (.inr ?_))), fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := empty hm ((hz hcd.2.1).mp rfl)
    exact (after_copy hE hS hA hm hi (by decide +kernel) hc hL h1 h2).1 ((last_iff hE hA.fixed hi hL.idx hcd.1).mp rfl)
        hpc
      e221b
  · obtain ⟨h1, h2⟩ := empty hm ((hz hcd.2.1).mp rfl)
    have hlt : i + 1 < a.rest.length := by
      have : ¬(i + 1 = a.rest.length) := fun h => absurd ((last_iff hE hA.fixed hi hL.idx hcd.1).mpr h) (by decide)
      omega
    exact ⟨hlt, (after_copy hE hS hA hm hi (by decide +kernel) hc hL h1 h2).2 hlt hpc e198b⟩
  · have h0 : (pointOf a.μ a.rest[i]).lowPoint.length ≠ 0 := fun h => absurd ((hz hcd.1).mpr h) (by decide)
    have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (24 * (pointOf a.μ a.rest[i]).lowPoint.length) :=
      (hm.regs .rdi _ rdi198).trans (sz24_eval w16)
    have hrdiN : (reg st1.data .rdi).toNat = 24 * (pointOf a.μ a.rest[i]).lowPoint.length := by
      rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24]
    have hb : BornIn c198 g (Bl a g qs) := born_loop rfl rfl hi hL mem_CB
    have hH1 := frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dF]) (by decide +kernel) hH
    refine (malloc_call (Stp := Stp) (P' := Q209 rt S σ0 a m0 i hi) (B := c209) (σ := σ209) hmal hSg hE
      (fun _ h => no_old h) hA hm hpc rfl e209 (by decide +kernel) hH1 hb (by rw [hrdiN]; omega) fun d2 h => ?_).mono
        fun _ h => h.imp_left fun h => .inr ⟨_, h⟩
    have hg : ∀ j < 55, gC σ209 [(.rax, 55)] [] (c198.envAt k g st.data) d2 j = g j := fun j hj =>
      gC_lt (n := 55) (by decide) (by decide) hj
    have hL' : LoopAt a i (gC σ209 [(.rax, 55)] [] (c198.envAt k g st.data) d2) :=
      ⟨(hg 51 (by decide)).trans hL.cnt, (hg 52 (by decide)).trans hL.idx, (hg 53 (by decide)).trans hL.src, by
        rw [hg 54 (by decide), hg 45 (by decide)]; exact hL.dst⟩
    refine ⟨fresh2_none (Nat.le_refl 8), al_loop rfl ((hg 2 (by decide)).trans (ghost2 hE hA.fixed)) hL',
      hc.congr fun j hj => hg j (by omega), hL', ⟨h0, ?_, ?_, w16, w24⟩, qs, hq, ?_⟩
    · show (rv w198.S1 .rbx).eval (c198.envAt k g st.data) = _
      rw [rbx198]
      exact sz24_eval w16
    · rw [hpi, ← w8]; rfl
    · rw [Bl_congr fun j hj => hg j (by omega), Tx_congr fun j hj => hg j (by omega)]
      rw [hrdiN] at h
      exact h.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, h2 3 (by decide) (by omega), h3⟩

/-- **From 209 to 216**: the point is copied. -/
theorem to_c216 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec Sg) (hSg : Sg + 336 ≤ S)
    (hE : Entry rt S σ0 a m0) (hStp : ∀ st, AllocStop st → Stp st) {i : Nat} (hi : i < a.rest.length)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c209 (Q209 rt S σ0 a m0 i hi) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c216 (Q216 rt S σ0 a m0 i hi) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨hc, hL, hPt, qs, hq, h⟩ := hA.p
  refine hA.walk hp w209 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact (stop_leaf hp hE hS hA (by decide +kernel) hm hpc e378 w378 (.inr ⟨rfl, by decide +kernel⟩)).mono
      fun _ h => .inr (hStp _ h)
  obtain ⟨h0, -⟩ | ⟨h0, hal, hH⟩ := h
  · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
  obtain ⟨p, hpi, ⟨⟨-, -, -, -, -, -, hp0, -⟩, hes⟩, -, -⟩ := src_claim hE hi
  have h57 : g 57 = p := Option.some.inj (hPt.buf.symm.trans hpi)
  have h24 := point_lt hes hp0
  have hrdi : reg st1.data .rdi = g 55 := hm.regs .rdi (.var 55) (by decide +kernel)
  have hrsi : reg st1.data .rsi = p := (hm.regs .rsi (.var 57) (by decide +kernel)).trans h57
  have hrdx : (reg st1.data .rdx).toNat = 24 * (pointOf a.μ a.rest[i]).lowPoint.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 56) (by decide +kernel)]
    show (g 56).toNat = _
    rw [hPt.size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h24]
  have hb : BornIn c209 g (Bl a g qs) := born_loop rfl rfl hi hL mem_CB
  have hpos : 0 < 24 * (pointOf a.μ a.rest[i]).lowPoint.length := by have := hPt.pos; omega
  have hap := (List.pairwise_cons.mp hH.2.2).1
  have hH1 := frame_heap hE hS (fun _ h => no_old h) hA hm (lim := [dR]) (by decide +kernel) hH
  refine (memcpy_call (Stp := Stp) (P' := Q216 rt S σ0 a m0 i hi) (B := c216) (σ := []) (new' := Bl a g qs) hcpy hSg hE
    (fun _ h => no_old h) hA hm hpc rfl e216 (by decide +kernel) hH1 (by rw [hrdi]; exact List.mem_cons_self) hrsi hrdx
    (es_mapped hes) hes.1 (src_ok hE (.inl (point_region hi hpi)) le_rfl (es_mapped hes)) (fun x hx => ?_) hb
    (Tx_in hc.lad (by rw [hq.1]; omega)) fun d2 h => ?_).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  · rw [hrdi]
    refine ⟨List.mem_cons_of_mem _ hx, fun he => ?_⟩
    have := hap x hx
    rw [he] at this
    unfold Apart at this
    simp only at this
    omega
  · rw [hrdi, bytesOf_eq hes.2 (len_Es _)] at h
    have hg : ∀ j, gC [] [] [] (c209.envAt k g st.data) d2 j = g j := fun j => rfl
    exact ⟨fresh2_none (Nat.le_refl 8), al_loop rfl (ghost2 hE hA.fixed) ⟨hL.cnt, hL.idx, hL.src, hL.dst⟩,
      hc.congr fun j _ => hg j, ⟨hL.cnt, hL.idx, hL.src, hL.dst⟩, ⟨hPt.pos, hPt.size, hPt.buf, hPt.len, hPt.offs⟩, h0,
          hal,
      qs, hq, h⟩

/-- **From 216**: the claim is written. -/
theorem from_c216 (hp : NativeRustcX64.Placed code k) (hS : 336 ≤ S) (hE : Entry rt S σ0 a m0) {i : Nat}
    (hi : i < a.rest.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c216 (Q216 rt S σ0 a m0 i hi) g st) :
    Eventually (step1 Host.exe) (Next rt S σ0 a m0 k i) st := by
  obtain ⟨hc, hL, hPt, h0, hal, qs, hq, hH⟩ := hA.p
  obtain ⟨p, hpi, ⟨⟨-, -, -, -, -, -, hp0, -⟩, hes⟩, -, -⟩ := src_claim hE hi
  have h24 := point_lt hes hp0
  have hb : ptBlk (g 55, pointOf a.μ a.rest[i]) = [(g 55, 24 * (pointOf a.μ a.rest[i]).lowPoint.length)] := by
    unfold ptBlk
    rw [ite_eq_right hPt.pos]
  have written : ∀ {st1 : MachineState}, Match (c216.envAt k g st.data) w216.S0 st1.data →
      Copied a ((g 55, pointOf a.μ a.rest[i]) :: qs) (i + 1) ∧
        HeapAt rt S σ0 m0 [] (Bl a g ((g 55, pointOf a.μ a.rest[i]) :: qs))
          (Tx a g ((g 55, pointOf a.μ a.rest[i]) :: qs)) st1.data := fun hm =>
    ⟨hq.succ hi rfl h0 hal, copy_heap hE hS hA rfl rfl hm hi (by decide +kernel)
      (vl := .var 58) (vp := .var 55) (vo := .var 59) (by decide +kernel) hc hL hq.1 hb
      (tx := [(g 55, (pointOf a.μ a.rest[i]).lowPoint.flatMap E.toBytes)]) (by rw [hb]; rfl) hH hPt.len
      (by omega) rfl hPt.offs⟩
  refine hA.walk hp w216 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm, hcd, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · obtain ⟨h1, h2⟩ := written hm
    exact (after_copy hE hS hA hm hi (by decide +kernel) hc hL h1 h2).1 ((last_iff hE hA.fixed hi hL.idx hcd.1).mp rfl)
        hpc
      e221c
  · obtain ⟨h1, h2⟩ := written hm
    have hlt : i + 1 < a.rest.length := by
      have : ¬(i + 1 = a.rest.length) := fun h => absurd ((last_iff hE hA.fixed hi hL.idx hcd.1).mpr h) (by decide)
      omega
    exact ⟨hlt, (after_copy hE hS hA hm hi (by decide +kernel) hc hL h1 h2).2 hlt hpc e198c⟩

/-- **The loop**, by the number of claims left. -/
theorem claims_loop (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec Sg)
    (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hStp : ∀ st, AllocStop st → Stp st) :
    ∀ (n i : Nat), i < a.rest.length → a.rest.length ≤ i + n → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtC a m0 k c198 (Q198 rt S σ0 a m0 i) g st →
      Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st
  | 0, i, hi, hn, _, _, _ => absurd hi (by omega)
  | n + 1, i, hi, hn, g, st, hA => by
    have step : ∀ st, Next rt S σ0 a m0 k i st →
        Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) ∨ Stp st) st :=
      fun st h => h.elim (fun h => .done _ (.inl h)) fun ⟨hlt, _, hA⟩ =>
        claims_loop hp hmal hcpy hSg hE hStp n (i + 1) hlt (by omega) hA
    refine Eventually.bind (from_c198 (Stp := Stp) hp hmal hSg hE hi hA) fun st h => ?_
    obtain (h | ⟨g, hA⟩) | h := h
    · exact step st h
    · refine Eventually.bind (to_c216 hp hcpy hSg hE hStp hi hA) fun st h => ?_
      obtain ⟨g, hA⟩ | h := h
      · exact Eventually.bind (from_c216 hp (by omega) hE hi hA) step
      · exact .done _ (.inr h)
    · exact .done _ (.inr h)

end

end

end ProverAsm.Whir.X64.PcsOpen
