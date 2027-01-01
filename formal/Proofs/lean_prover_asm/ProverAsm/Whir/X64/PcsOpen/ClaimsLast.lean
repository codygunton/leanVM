module

public import ProverAsm.Whir.X64.PcsOpen.ClaimsLoop
import all ProverAsm.Whir.X64.PcsOpen.Edges
import ProverAsm.Contract.Commit.MerklePre
import ProverAsm.Contract.Layout.ArgsUnique

/-!
# `pcs::open`: the out-of-domain claim

From the loop's end to directive 266: the out-of-domain point is copied, its claim is the last, and the old point is free. So all claims of the opening are in one new block.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus (wordsLE)
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The out-of-domain claim. -/
def oodPoint (a : PcsOpenArgs) : StackPoint := ⟨0, a.z, a.v⟩

/-- The facts at 229: `malloc`'s answer for the out-of-domain point. -/
def Q229 [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps, Copied a m0 g c ps ∧ ps.length = a.rest.length ∧ g 61 = BitVec.ofNat 64 (24 * a.z.length) ∧
    (g 60 = 0 ∧ NullAt m0 k 229 d ∨ g 60 ≠ 0 ∧ (g 60).toNat % 8 = 0 ∧ HeapAt rt S σ0 m0 [] ((g 60, 24 * a.z.length) :: copyBlocks a g c ps) (copyText a g ps) d)

/-- The facts at 239: the point is copied. -/
def Q239 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps, Copied a m0 g c ps ∧ ps.length = a.rest.length ∧ g 62 = off (g 45) (56 * ps.length) ∧ g 60 ≠ 0 ∧ (g 60).toNat % 8 = 0 ∧
    HeapAt rt S σ0 m0 [] ((g 60, 24 * a.z.length) :: copyBlocks a g c ps) ((g 60, ptBytes (oodPoint a)) :: copyText a g ps) d

/-- **The facts at 266**: all claims are copied, the out-of-domain claim last, and the old point's block is free. -/
def Q266 [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ c ps, Copied a m0 g c ps ∧ ps.length = a.rest.length ∧ g 60 ≠ 0 ∧ (g 60).toNat % 8 = 0 ∧
    HeapAt rt S σ0 m0 [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(g 60, oodPoint a)])) (copyText a g (ps ++ [(g 60, oodPoint a)])) d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k Sg : Nat} {Stp : MachineState → Prop}

theorem Copied.same {g g' : Nat → BitVec 64} {c : Nat} {ps : List (BitVec 64 × StackPoint)} (h : Copied a m0 g c ps) (e : ∀ j < 51, g' j = g j) : Copied a m0 g' c ps where
  lad := ⟨(e _ (by decide)).trans h.lad.mu, (e _ (by decide)).trans h.lad.arr, (e _ (by decide)).trans h.lad.cnt, by rw [e 40 (by decide), e 41 (by decide)]; exact h.lad.al, (e _ (by decide)).trans h.lad.len,
    h.lad.size, ⟨(e _ (by decide)).trans h.lad.caps.1, (e _ (by decide)).trans h.lad.caps.2⟩⟩
  ood := ⟨(e _ (by decide)).trans h.ood.1, (e _ (by decide)).trans h.ood.2.1, (e _ (by decide)).trans h.ood.2.2.1, (e _ (by decide)).trans h.ood.2.2.2⟩
  count := (e _ (by decide)).trans h.count
  al := by rw [e 45 (by decide)]; exact h.al
  done := h.done
  le := h.le
  ptrs := h.ptrs

/-- The out-of-domain point in the caller's memory: as long as the stack's point, in the old block, which is no memory of the runtime's. -/
theorem ood_src (hE : Entry rt S σ0 a m0) (hz : a.z.length = a.μ) : 0 < a.z.length ∧ 24 * a.z.length < 2 ^ 64 ∧ EsAt m0.dmem a.zBuf a.z ∧ a.z.length ≤ wordOf m0.dmem (off a.committed proverDataBytes) 8 ∧
    Mapped m0.dmem a.zBuf (24 * a.z.length) ∧ ∀ i < 24 * a.z.length, ¬HeapBase σ0 m0 [] (a.zBuf + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (a.zBuf + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, ⟨⟨⟨cap, hcap, -, -, hle, -⟩, hes⟩, -⟩, -⟩ := hE.com
  have hw : wordOf m0.dmem (off a.committed proverDataBytes) 8 = cap := (ProverAsm.Bus.X64.wordAt_of_usizeAt hcap).2
  have hpos : 0 < a.z.length := by
    have := hE.adm
    unfold Whir.Admissible Whir.minLogStack at this
    omega
  have hm : Mapped m0.dmem a.zBuf (24 * a.z.length) := by
    have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hes.2
    rwa [show (a.z.flatMap E.toBytes).length = 24 * a.z.length from ptBytes_length (oodPoint a)] at this
  have hr := hE.regs.1 (a.oodBlock m0.dmem) (by simp)
  have hnw := hes.1
  unfold NoWrap at hnw
  refine ⟨hpos, by have : a.μ ≤ 64 := by { have := hE.adm; unfold Whir.Admissible Whir.maxLogStack at this; omega }; omega, hes, hw ▸ hle, hm, fun i hi => ⟨?_, ?_⟩⟩
  · have hi' : i < (a.oodBlock m0.dmem).2 := by show i < 24 * wordOf _ _ _; rw [hw]; exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 24 hle)
    rintro (h1 | h1 | ⟨_, h1, _⟩)
    · exact hr.2.1 i hi' h1
    · have h2 := hm i hi
      rw [Option.isNone_iff_eq_none.mp h1] at h2; cases h2
    · cases h1
  · exact Fragment.not_scratchRet_of_offStack hE.rtPre.1 hr.1 (inRange_lt (by show i < 24 * wordOf _ _ _; rw [hw]; exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left 24 hle)))

/-- **From the loop's end to `malloc`'s answer for the out-of-domain point.** -/
theorem to_c229 (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hStp : Names m0 k Stp) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hz : a.z.length = a.μ) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c221 (Q221 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c229 (Q229 k rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, hC, hl, hH⟩ := hA.p
  obtain ⟨hpos, hlt, -⟩ := ood_src hE hz
  have h49 := hC.ood.2.2.1
  refine hA.walk hp w221 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h := (test_zero hcd.1).mp rfl
    change g 49 = 0 at h
    rw [h49] at h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by show ¬ a.z.length = 0; omega)
  have e24 : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (g 49) 8#64) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (g 49) 8#64) 2#64) = BitVec.ofNat 64 (24 * a.z.length) := by
    rw [h49, mul64, mul64, add64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega
  have hrn : (reg st1.data .rdi).toNat = 24 * a.z.length := by
    rw [show reg st1.data .rdi = _ from (hm.regs .rdi _ rfl).trans e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hH1 := heap_frame hE hS hA (by decide +kernel) hm (by decide +kernel) hH
  refine (malloc_call (Stp := Stp) (P' := Q229 k rt S σ0 a m0) hmal hStp hSg hE (fun _ h => no_old h) hA hm hpc rfl e229 (by decide +kernel) hH1 (BornIn.nil rfl) (by rw [hrn]; omega)
    fun d2 h => ⟨fresh2_none (by decide), (fun q hq => by cases hq), c, ps, hC.same fun j hj => ?_, hl, e24, ?_⟩).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  · interval_cases j <;> rfl
  · rw [hrn] at h
    exact h.elim (fun h => .inl ⟨h.1, h.2.1⟩) fun ⟨h1, h2, h3⟩ => .inr ⟨h1, h2 3 (by decide) (by omega), h3⟩

/-- **A refused allocation of the out-of-domain point**: the code goes through two blocks to the stop. -/
theorem stop_ood (hp : NativeRustcX64.Placed code k) (hE : Entry rt S σ0 a m0) (hS : 336 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (hA : AtC a m0 k c229 P g st)
    (hm : Match (c229.envAt k g st.data) w229.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 376)) : Eventually (step1 Host.exe) AllocStop st1 := by
  have hcA : cutOk c229 = true := by decide +kernel
  have hB : At2 k m0 336 (Out a m0) NoH (stopC 376 382 (rbxR 61)) (fun _ _ => True) (gOf [] (c229.envAt k g st.data)) st1 (rtRel (Out a m0)) := by
    refine hA.next_out (B := stopC 376 382 (rbxR 61)) (H' := NoH) (σ := []) (p := 1) (lim := []) hm hpc e376 (fresh2_none (B := stopC 376 382 (rbxR 61)) (Nat.le_refl 1)) (fun q hq => by cases hq) (fun q hq => by cases hq) (fun q hq => ?_) trivial
    refine cov_out hE hS (old := []) (fun _ h => absurd h List.not_mem_nil) (g := g) (A := c229) rfl rfl (List.mem_singleton_self _) (fun q hq => (limOk_spec (g := g) hcA (L := c229.dirty ++ []) (limOk_append (cutOk_spec hcA).2.2.2.1 rfl) hq).imp id
      fun ⟨h0, b, n, hr, hn⟩ b' n' hr' => ?_) q hq
    exact absurd h0 List.not_mem_nil
  refine hB.walk hp w376 ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have hC : At2 k m0 336 (Out a m0) NoH (stopC 378 382 (rbxR 61)) (fun _ _ => True) (gOf [] ((stopC 376 382 (rbxR 61)).envAt k (gOf [] (c229.envAt k g st.data)) st1.data)) st2 (rtRel (Out a m0)) := by
    refine hB.next_out (B := stopC 378 382 (rbxR 61)) (H' := NoH) (σ := []) (p := 1) (lim := []) hm2 hpc2 e378b (fresh2_none (B := stopC 378 382 (rbxR 61)) (Nat.le_refl 1)) (fun q hq => by cases hq) (fun q hq => by cases hq) (fun q hq => ?_) trivial
    refine cov_out hE hS (old := []) (fun _ h => absurd h List.not_mem_nil) (A := stopC 376 382 (rbxR 61)) rfl rfl (List.mem_singleton_self _) (fun q hq => ?_) q hq
    rw [show q = dF from List.mem_singleton.mp hq]
    exact .inl ⟨rfl, by decide⟩
  refine hC.walk hp w378b ⟨rfl, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  refine .inr ⟨hpc3.1, ?_⟩
  rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ rfl]
  exact (by decide : BitVec.ofNat 64 8 ≠ 0)

/-- **From `malloc`'s answer to the copied point**, or the stop. -/
theorem to_c239 (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt Sg) (hSg : Sg + 336 ≤ S) (hE : Entry rt S σ0 a m0) (hz : a.z.length = a.μ) (hStp : Names m0 k Stp) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c229 (Q229 k rt S σ0 a m0) g st) : Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c239 (Q239 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, hC, hl, h61, hH⟩ := hA.p
  obtain ⟨hpos, hlt, hes, hle, hmp, hoff⟩ := ood_src hE hz
  have hg8 : g 8 = BitVec.ofNat 64 a.rest.length := by
    rw [show g 8 = _ from hA.fixed.regs .r8, ← hE.r8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ProverAsm.Runtime.At2.walkReach hp hA w229 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ hr => ?_, fun st1 ⟨hm, hcd, hpc⟩ _ => ?_, trivial⟩
  · obtain ⟨-, hN⟩ | ⟨h0, -⟩ := hH
    · exact hStp.stop (by decide) hA.pc hN hr (stop_ood hp hE hS hA hm hpc)
    · exact absurd ((test_zero hcd.1).mp rfl) h0
  obtain ⟨h0, -⟩ | ⟨hne, hal, hH⟩ := hH
  · exact absurd ((test_zero hcd.1).mpr h0) (by decide)
  have hH1 := heap_frame hE hS hA (by decide +kernel) hm (by decide +kernel) hH
  have hrdi : reg st1.data .rdi = g 60 := hm.regs .rdi _ rfl
  have hrsi : reg st1.data .rsi = a.zBuf := (hm.regs .rsi _ rfl).trans hC.ood.2.1
  have hrdx : (reg st1.data .rdx).toNat = 24 * a.z.length := by
    rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ rfl).trans h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hne2 : ∀ x ∈ copyBlocks a g c ps, x ≠ (g 60, 24 * a.z.length) := fun x hx he => by
    have h1 := (List.pairwise_cons.mp hH.2.2).1 x hx
    rw [he] at h1
    unfold Apart at h1
    simp only at h1
    omega
  have hbytes : NativeRustcX64.bytesOf m0.dmem a.zBuf (24 * a.z.length) = ptBytes (oodPoint a) := bytesOf_eq hes.2 (ptBytes_length (oodPoint a))
  have e62 : BinOp.add.apply .W64 (g 45) (BinOp.mul.apply .W64 (g 8) 56#64) = off (g 45) (56 * ps.length) := by
    rw [hg8, hl, mul64, add64, off, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hx : (g 45, 56 * (a.rest.length + 1)) ∈ copyBlocks a g c ps := List.mem_cons_self
  refine (memcpy_call (Stp := Stp) (new' := copyBlocks a g c ps) (P' := Q239 rt S σ0 a m0) hcpy hSg hE (fun _ h => no_old h) hA hm hpc rfl e239 (by decide +kernel) hH1
    (s := a.zBuf) (n := 24 * a.z.length) (by rw [hrdi]; exact List.mem_cons_self) hrsi hrdx hmp hes.1 hoff (fun x hx => ⟨List.mem_cons_of_mem _ hx, by rw [hrdi]; exact hne2 x hx⟩) (BornIn.nil rfl) (copy_in (Nat.le_succ_of_le (Nat.le_of_eq hl)) hC.lad.size.2.2)
    fun d2 h => ?_).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  rw [hrdi, hbytes] at h
  obtain ⟨⟨τ, h2⟩, -, -⟩ := id h
  obtain ⟨bm, bw, -, -, -, -⟩ := h2.rtAt.2.1.2.2 _ (h2.mem_live (List.mem_cons_of_mem _ hx))
  have add : ∀ j, off (g 45) (56 * ps.length) + BitVec.ofNat 64 j = g 45 + BitVec.ofNat 64 (56 * ps.length + j) := fun j => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have r6 : (c239.regions (gC σ239 [] [] (c229.envAt k g st.data) d2))[6]? = some (off (g 45) (56 * ps.length), 56) := by
    rw [Cut.regions_get]; exact congrArg (fun x => some (x, 56)) e62
  have e6 : (off (g 45) (56 * ps.length)).toNat = (g 45).toNat + 56 * ps.length := by
    unfold NoWrap at bw; rw [off]; exact toNat_add_ofNat _ _ (by simp only at bw; omega)
  refine ⟨fresh_last rfl (by decide) r6 (by decide) (fun j hj => by rw [add]; exact bm _ (by simp only; omega)) (by unfold NoWrap at bw ⊢; rw [e6]; simp only at bw; omega)
    (fun j hj => by rw [add]; exact base_out hE hS (fun _ h => no_old h) (h2.base _ (List.mem_cons_of_mem _ hx) _ (inRange_lt (by simp only; omega)))) fun r hr b2 n2 hb2 => by
      obtain ⟨l1, -, l2⟩ := low_mine hA (by decide +kernel) (by decide +kernel) (fun j hj => gC_low (σ := σ239) (res := []) (resM := []) (by decide) (by decide) hj) hr hb2
      exact .inl ⟨l1, l2⟩,
    fun q hq => ?_, c, ps, hC.same fun j hj => ?_, hl, e62, hne, hal, h⟩
  · rw [List.mem_singleton.mp hq]
    have b6 : (c239.envAt k (gC σ239 [] [] (c229.envAt k g st.data) d2) d2).base 6 = off (g 45) (56 * ps.length) := Env.base_eq (n := 56) (by exact r6)
    show BinOp.add.apply .W64 (g 45) (BinOp.mul.apply .W64 (g 8) 56#64) = (c239.envAt k (gC σ239 [] [] (c229.envAt k g st.data) d2) d2).base 6 + _
    rw [b6, e62]
    exact (BitVec.add_zero _).symm
  · interval_cases j <;> rfl

/-- The words of the out-of-domain claim's value, at any time before the opening. -/
theorem ood_value (hE : Entry rt S σ0 a m0) {new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {d : MachineData} (hH : HeapAt rt S σ0 m0 [] new txt d) :
    ∀ j (h : j < 3), UsizeAt d.dmem (off a.committed (200 + 8 * j)) ((ProverAsm.Statement.limbWords a.v)[j]'h) := fun j hj => by
  obtain ⟨-, -, ⟨-, -, h32⟩, -⟩ := hE.com
  rw [show (⟨0, a.z, a.v⟩ : StackPoint).value = a.v from rfl, toBytes_words] at h32
  have hw : ∀ w ∈ ProverAsm.Statement.limbWords a.v, w < 2 ^ 64 := fun w hw => by
    simp only [ProverAsm.Statement.limbWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact UInt64.toNat_lt _
  have h := us_of_bytes hw h32 j hj
  rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
  exact com_word hE (fun _ h => no_old h) hH (by show 200 + 8 * j + 8 ≤ 240; omega) (by rw [show 200 + 8 * j = proverDataBytes + (32 + 8 * j) by show _ = 168 + _; omega]; exact h)

/-- **From the copied point to directive 266**: the last claim is written and the old point is freed. -/
theorem to_c266 (hp : NativeRustcX64.Placed code k) (hfree : FreeSpec rt Sg) (hSg : Sg + 336 ≤ S) (hS2 : 352 ≤ S) (hE : Entry rt S σ0 a m0) (hz : a.z.length = a.μ) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC a m0 k c239 (Q239 rt S σ0 a m0) g st) : Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c266 (Q266 rt S σ0 a m0) g st) ∨ Stp st) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, hC, hl, h62, hne, hal, hH⟩ := hA.p
  obtain ⟨hpos, hlt, hes, hle, hmp, hoff⟩ := ood_src hE hz
  have b1 : (c239.envAt k g st.data).base 1 = a.committed := Env.base_eq (n := 240) (by
    show (c239.regions g)[1]? = _
    rw [Cut.regions_get]; exact congrArg (fun x => some (x, 240)) ((hA.fixed.regs .rsi).trans hE.rsi))
  have l200 := load_usize (env := c239.envAt k g st.data) (r := 1) (b := a.committed) (o := 200) b1 (ood_value hE hH 0 (by decide))
  have l208 := load_usize (env := c239.envAt k g st.data) (r := 1) (b := a.committed) (o := 208) b1 (ood_value hE hH 1 (by decide))
  have l216 := load_usize (env := c239.envAt k g st.data) (r := 1) (b := a.committed) (o := 216) b1 (ood_value hE hH 2 (by decide))
  have hb0 : ptBlocks (ps ++ [(g 60, oodPoint a)]) = ptBlocks ps ++ [(g 60, 24 * a.z.length)] := by rw [ptBlocks_append]; exact congrArg (_ ++ ·) (ite_eq_left hpos)
  have ht0 : ptText (ps ++ [(g 60, oodPoint a)]) = ptText ps ++ [(g 60, ptBytes (oodPoint a))] := by rw [ptText_append]; exact congrArg (_ ++ ·) (ite_eq_left hpos)
  have hH' : HeapAt rt S σ0 m0 [] (copyBlocks a g c (ps ++ [(g 60, oodPoint a)])) (slotText (g 45) ps ++ (ptText (ps ++ [(g 60, oodPoint a)]) ++ ladText a g)) st.data := by
    refine hH.reorder ?_ fun t ht => ?_
    · rw [copyBlocks, copyBlocks, hb0, List.append_assoc]
      exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.perm_middle.symm))
    · rw [ht0] at ht
      simp only [copyText, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
      tauto
  have hv : [Sym.var 49, .var 60, .var 49, .var 50, .load 1 200 8, .load 1 208 8, .load 1 216 8].map (·.eval (c239.envAt k g st.data)) = (claimWords (g 60) (oodPoint a)).map (BitVec.ofNat 64) := by
    show [g 49, g 60, g 49, g 50, (c239.envAt k g st.data).load 1 200 8, (c239.envAt k g st.data).load 1 208 8, (c239.envAt k g st.data).load 1 216 8] = _
    rw [hC.ood.2.2.1, hC.ood.2.2.2, l200, l208, l216]
    simp [claimWords, ProverAsm.Statement.limbWords, oodPoint]
  have hws : ∀ w ∈ claimWords (g 60) (oodPoint a), w < 2 ^ 64 := fun w hw => by
    simp only [claimWords, ProverAsm.Statement.limbWords, oodPoint, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact BitVec.isLt _
    · omega
    · decide
    all_goals exact UInt64.toNat_lt _
  refine hA.walk hp w239 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · have h : g 47 = 0 := eq_of_beq (show (g 47 == 0) = true from hcd.1)
    rw [hC.ood.1] at h
    have hcap : wordOf m0.dmem (off a.committed proverDataBytes) 8 < 2 ^ 64 := by
      obtain ⟨-, -, ⟨⟨⟨cap, hcap, -⟩, -⟩, -⟩, -⟩ := hE.com
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hcap).2]; exact hcap.1
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap] at this
    exact absurd this (by show ¬ wordOf _ _ _ = 0; omega)
  have hst := store hE hS hA hm ⟨by rw [Cut.regions_get]; exact congrArg (fun x => some (x, 56)) h62, rfl⟩ (by decide +kernel) (by decide +kernel) hv hws (Nat.le_of_eq hl) hC.lad.size.2.2 hH'
  refine (free_call (Stp := Stp) (P' := Q266 rt S σ0 a m0) hfree hSg hE (fun _ h => no_old h) hA hm hpc rfl e266 (by decide +kernel) hst (b := a.oodBlock m0.dmem) ((hm.regs .rdi _ rfl).trans hC.ood.2.1)
    (.inr ⟨rfl, List.not_mem_nil, rfl, rfl⟩) (List.Sublist.refl _) (fun r hr b n hrn => ?_) (fun t ht => ⟨ht, copy_in (by rw [List.length_append]; exact Nat.le_of_eq (congrArg (· + 1) hl)) hC.lad.size.2.2 t ht⟩) fun d2 h => ⟨?_, fun q hq => ?_, c, ps, hC.same fun j hj => ?_, hl, hne, hal, h⟩).mono fun _ h => h.imp_left fun h => ⟨_, h⟩
  · have hr : r = 6 := by simpa [c239] using hr
    subst hr
    have hrn' : some (g 62, 56) = some (b, n) := hrn
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrn')
    exact ⟨_, List.mem_cons_self, fun i hi' => by rw [h62, off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt (by simp only; omega)⟩
  · obtain ⟨⟨τ, h2⟩, -, -⟩ := id h
    have hs := stk hE
    have e63 : (gC σ266 [] [] (c239.envAt k g st.data) d2) 63 = rspOf m0 - BitVec.ofNat 64 352 := by
      show (c239.envAt k g st.data).base 0 + BitVec.ofInt 64 (-16) = _
      rw [Env.base_eq (n := 344) (show (c239.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 336, 344) by rw [Cut.regions_get]; exact congrArg (fun x => some (x, 344)) (base17 hA.fixed))]
      rw [show (rspOf m0 - BitVec.ofNat 64 352) = rspOf m0 - BitVec.ofNat 64 336 - BitVec.ofNat 64 16 by rw [BitVec.sub_sub, ← BitVec.ofNat_add], BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 16)]
      rfl
    have r6 : (c266.regions (gC σ266 [] [] (c239.envAt k g st.data) d2))[6]? = some (rspOf m0 - BitVec.ofNat 64 352, 16) := by
      rw [Cut.regions_get]; exact congrArg (fun x => some (x, 16)) e63
    have e : ∀ j < 16, (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 352 + j := fun j hj => by
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hE hS2]; omega), rsp_sub hE hS2]
    refine fresh_last rfl (by decide) r6 (by decide) (fun j hj => ?_) (by unfold NoWrap; rw [rsp_sub hE hS2]; omega) (fun j hj => below_out hE hS (by rw [e j hj]; omega) (by rw [e j hj]; omega)) fun r hr b2 n2 hb2 => by
      obtain ⟨l1, -, l2⟩ := low_mine hA (by decide +kernel) (by decide +kernel) (fun j hj => gC_low (σ := σ266) (res := []) (resM := []) (by decide) (by decide) hj) hr hb2
      exact .inl ⟨l1, l2⟩
    have hn := (stOk hE (old := [a.oodBlock m0.dmem]) (fun _ h => List.mem_singleton.mp h) (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j) ((scr_iff hE).mpr (by rw [e j hj]; omega))).1
    cases he : d2.dmem.get? (rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 j) with
    | none => exact absurd (h2.none (by rw [he]; rfl)) hn
    | some _ => rfl
  · have b0 : ∀ B : Cut2, B.rs[0]? = some (17, 344) → (B.envAt k (gC σ266 [] [] (c239.envAt k g st.data) d2) d2).base 0 = rspOf m0 - BitVec.ofNat 64 336 := fun B hB => Env.base_eq (n := 344) (by
      show (B.regions _)[0]? = _
      rw [Cut.regions_get, hB]; exact congrArg (fun x => some (x, 344)) ((gC_low (σ := σ266) (res := []) (resM := []) (by decide) (by decide) (by decide)).trans (base17 hA.fixed)))
    have b0' : (c239.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 336 := Env.base_eq (n := 344) (by
      show (c239.regions g)[0]? = _
      rw [Cut.regions_get]; exact congrArg (fun x => some (x, 344)) (base17 hA.fixed))
    have b6 : (c266.envAt k (gC σ266 [] [] (c239.envAt k g st.data) d2) d2).base 6 = rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofInt 64 (-16) := by
      refine (Env.base_eq (n := 16) (b := (c239.envAt k g st.data).base 0 + BitVec.ofInt 64 (-16)) ?_).trans (by rw [b0'])
      show (c266.regions _)[6]? = _
      rw [Cut.regions_get]; rfl
    simp only [c266, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (c266.envAt k _ d2).base 0 + BitVec.ofInt 64 (-8) = (c266.envAt k _ d2).base 6 + BitVec.ofInt 64 8
      rw [b0 _ rfl, b6, BitVec.add_assoc]; rfl
    · show (c266.envAt k _ d2).base 0 + BitVec.ofInt 64 (-16) = (c266.envAt k _ d2).base 6 + BitVec.ofInt 64 0
      rw [b0 _ rfl, b6]; exact (BitVec.add_zero _).symm
  · interval_cases j <;> rfl

/-- **From the ladder's end to directive 266**: the claims of the opening are copied, or an allocation is refused. -/
theorem claims_done (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hfree : FreeSpec rt Sg) (hSg : Sg + 336 ≤ S) (hS2 : 352 ≤ S) (hE : Entry rt S σ0 a m0) (hz : a.z.length = a.μ) (hn : a.rest.length < 512)
    (hStp : Names m0 k Stp) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c123 (Q123 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, AtC a m0 k c266 (Q266 rt S σ0 a m0) g st) ∨ Stp st) st := by
  refine Eventually.bind (copied_step hp hmal hcpy hSg hE hn hStp hA) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  refine Eventually.bind (to_c229 hp hmal hStp hSg hE hz h) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  refine Eventually.bind (to_c239 hp hcpy hSg hE hz hStp h) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  exact to_c266 hp hfree hSg hS2 hE hz h

end
end

#guard_axioms claims_done

end ProverAsm.Whir.X64.PcsOpen
