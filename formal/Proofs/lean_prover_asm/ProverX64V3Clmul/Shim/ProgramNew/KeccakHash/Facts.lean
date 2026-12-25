module

public import ProverX64V3Clmul.Shim.ProgramNew.Contract
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Model
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# `keccak_hash`: where things are, what its states keep

From the entry state `m0` (`KeccakHashPre`): its addresses as numbers (`Geo`, `geo_of`); the frame at
`frAt m0`, 528 bytes below the entry's RSP, its bytes `fb`; what every state between two walks keeps
(`Fr`: RSP, `out` in RBX, RBP, the pushed registers in their slots, memory as at the entry but in the
`S` bytes below RSP, the direction flag clear) and how a step keeps it (`Fr.step`); the input, the
round constants and `memcpy`'s GOT slot as at the entry; the state's bytes in the frame (`St`) and
`keccak_f` on them (`kf_pre`, `kf_post`); a walk's bytes in the frame (`walk_fb`) and outside its
writes (`walk_low`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Keccak (lanesOf keccakFTables)
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub VerifierKeccakFPre VerifierKeccakFPost
  verifierKeccakFStack tablesAt_below)

@[expose] public section

/-- The frame's address: 528 below the entry's RSP. -/
def frAt (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 528

/-- The frame's byte `o` in `d`. -/
def fb (m0 d : MachineData) (o : Nat) : UInt8 := (d.dmem.get? (frAt m0 + BitVec.ofNat 64 o)).getD 0

/-- `KeccakHashPre`'s addresses as numbers, `n` the input's length. -/
structure Geo (S : Nat) (m0 : MachineData) (n : Nat) : Prop where
  hS : 1008 ≤ S
  s : S ≤ (rspOf m0).toNat
  s8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  o : (reg m0 .rdi).toNat + 32 ≤ 2 ^ 64
  os : (reg m0 .rdi).toNat + 32 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat
  d : (reg m0 .rsi).toNat + n ≤ 2 ^ 64
  ds : 0 < n → (reg m0 .rsi).toNat + n ≤ (rspOf m0).toNat - S ∨
    (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat

/-- **What every state between two walks keeps**, RSP `o` bytes into the frame. -/
structure Fr (S : Nat) (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  rsp : reg d .rsp = frAt m0 + BitVec.ofNat 64 o
  rbx : reg d .rbx = reg m0 .rdi
  rbp : reg d .rbp = reg m0 .rbp
  slots : ∀ p ∈ slots, ∀ i < 8,
    d.dmem.get? (frAt m0 + BitVec.ofNat 64 (p.1 + i)) = some (byteOf (reg m0 p.2) i)
  same : ∀ p : BitVec 64, ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) →
    d.dmem.get? p = m0.dmem.get? p
  kept : Kept m0.dmem d.dmem
  df : d.df = false

/-- **The sponge's state in the frame** holds the lanes `A`. -/
def St (m0 d : MachineData) (A : KeccakState) : Prop :=
  ∀ j < 200, fb m0 d (8 + j) = (lanesBytes A).getD j 0

end

public section

/-! ## Addresses -/

/-- A range none of whose bytes is in `[lo, hi)` lies on one side of it. -/
theorem side_of_bytes {a : BitVec 64} {n lo hi : Nat} (hnw : a.toNat + n ≤ 2 ^ 64) (hn : 0 < n)
    (hlh : lo < hi) (h : ∀ i < n, ¬(lo ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < hi)) : a.toNat + n ≤ lo ∨ hi ≤ a.toNat := by
  by_cases h1 : a.toNat + n ≤ lo
  · exact .inl h1
  · refine .inr (Nat.le_of_not_lt fun h2 ↦ ?_)
    by_cases h3 : lo ≤ a.toNat
    · refine h 0 hn ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
    · refine h (lo - a.toNat) (by omega) ⟨?_, ?_⟩ <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega

theorem scratchRet_iff {m : MachineData} {S : Nat} (hs : S ≤ (rspOf m).toNat)
    (hs8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub hs]; omega), rsp_sub hs]
  omega

theorem scratch_iff {m : MachineData} {S : Nat} (hs : S ≤ (rspOf m).toNat) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have := (rspOf m).isLt
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub hs]; omega), rsp_sub hs]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

theorem geo_of (hpre : KeccakHashPre rt S σ bs m0) (hS : 1008 ≤ S) : Geo S m0 bs.length := by
  obtain ⟨⟨⟨hs, hs8, -⟩, -⟩, -, -, -, hobj, -⟩ := hpre
  obtain ⟨-, hno, hso⟩ := hobj _ (List.mem_cons_self ..)
  obtain ⟨-, hnd, hsd⟩ := hobj (reg m0 .rsi, bs.length) (by simp)
  refine ⟨hS, hs, hs8, hno, ?_, hnd, fun hn ↦ ?_⟩
  · exact side_of_bytes hno (by decide) (by omega) fun i hi h ↦
      (hso i hi).2 ((scratchRet_iff hs hs8).mpr h)
  · exact side_of_bytes hnd hn (by omega) fun i hi h ↦
      (hsd i hi).2 ((scratchRet_iff hs hs8).mpr h)

/-- A byte of the call's stack is data memory at the entry. -/
theorem stack_mapped (hpre : KeccakHashPre rt S σ bs m0) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? p).isSome := by
  obtain ⟨hs, hs8, hmap⟩ := hpre.1.1
  have := hmap (p.toNat - ((rspOf m0).toNat - S)) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (p.toNat - ((rspOf m0).toNat - S)) = p by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub hs]; have := p.isLt; omega), rsp_sub hs]
    omega] at this

end

section
variable {S n : Nat} {m0 : MachineData}

theorem frAt_toNat (g : Geo S m0 n) : (frAt m0).toNat = (rspOf m0).toNat - 528 :=
  rsp_sub (by have := g.s; have := g.hS; omega)

theorem frAt_add (g : Geo S m0 n) {o : Nat} (ho : o < 536) :
    (frAt m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 528 + o := by
  have := g.s; have := g.hS; have := g.s8
  rw [toNat_add_ofNat _ _ (by rw [frAt_toNat g]; omega), frAt_toNat g]

theorem frAt_528 (m0 : MachineData) (i : Nat) :
    frAt m0 + BitVec.ofNat 64 (528 + i) = rspOf m0 + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, frAt, BitVec.sub_add_cancel]

/-- Input byte `i` as an address. -/
theorem src_add (g : Geo S m0 n) {i : Nat} (hi : i < n) :
    (reg m0 .rsi + BitVec.ofNat 64 i).toNat = (reg m0 .rsi).toNat + i :=
  toNat_add_ofNat _ _ (by have := g.d; omega)

/-! ## A step -/

/-- The pushed registers' slots are the frame's bytes 488 to 527. -/
theorem slots_bound : ∀ p ∈ slots, 488 ≤ p.1 ∧ p.1 + 8 ≤ 528 := by decide

/-- **A step keeps `Fr`**: RBX and RBP kept, memory changed only below the pushed registers. -/
theorem Fr.step (g : Geo S m0 n) {o o' : Nat} {d d' : MachineData} (h : Fr S m0 o d)
    (hrsp : reg d' .rsp = frAt m0 + BitVec.ofNat 64 o') (hrbx : reg d' .rbx = reg d .rbx)
    (hrbp : reg d' .rbp = reg d .rbp)
    (hs : ∀ p : BitVec 64, ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40) →
      d'.dmem.get? p = d.dmem.get? p) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) :
    Fr S m0 o' d' where
  rsp := hrsp
  rbx := hrbx.trans h.rbx
  rbp := hrbp.trans h.rbp
  slots p hp i hi := by
    have hb := slots_bound p hp
    have := g.s; have := g.hS
    rw [hs _ (by rw [frAt_add g (by omega)]; omega)]
    exact h.slots p hp i hi
  same p hp := (hs p (by omega)).trans (h.same p hp)
  kept p hp := hk p (h.kept p hp)
  df := hdf.trans h.df

variable [Kraken.Labels]

/-- **The bytes a walk leaves**: outside the frame's first 488 bytes, where its writes lie, memory is
the walk's start's. -/
theorem walk_low (g : Geo S m0 n) {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (hwf : env.WFRo) (h0 : env.regions[0]? = some (frAt m0, 536))
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 488) (p : BitVec 64)
    (hp : ¬((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40)) :
    d'.dmem.get? p = env.mem0.get? p := by
  refine hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hp ?_
  obtain ⟨hr, hle⟩ := hw w hw'
  rw [hr, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [frAt_toNat g] at h1 h2
  have := g.s; have := g.hS
  omega

/-- **A frame byte after a walk**: the newest write's, else the start's. -/
theorem walk_fb {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    (h0 : env.regions[0]? = some (frAt m0, 536)) {o : Nat} (ho : o < 536) :
    fb m0 d' o = ((findWrite 0 o S'.mem).map fun vt ↦ byteOf (vt.1.eval env) vt.2).getD
      ((env.mem0.get? (frAt m0 + BitVec.ofNat 64 o)).getD 0) := by
  rw [fb, hm.mem 0 _ 536 h0 o ho]
  unfold memByte
  cases findWrite 0 o S'.mem <;> rfl

omit [Kraken.Labels] in
/-- **A byte of a word loaded from the frame.** -/
theorem byteOf_frame {d : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {o t : Nat} (ht : t < 8) :
    byteOf ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 o 8) t = fb m0 d (o + t) := by
  rw [byteOf_load ht (by omega)]
  rfl

end

/-! ## Read-only data -/

section
variable [Kraken.Labels] {rt : Runtime} {S o : Nat} {σ : RtState} {bs : List UInt8}
  {m0 d : MachineData}

/-- **The input is as at the entry.** -/
theorem Fr.src (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) {i : Nat}
    (hi : i < bs.length) :
    d.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 i) = some (bs.getD i 0) := by
  have := g.ds (by omega)
  rw [h.same _ (by rw [src_add g hi]; omega), hpre.2.2.2.1 i hi, List.getD_eq_getElem _ _ hi]

/-- **`memcpy`'s slot is as at the entry.** -/
theorem Fr.got (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) {i : Nat}
    (hi : i < 8) : d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "memcpy").toBitVec i) := by
  have hn := hpre.1.2.2.2.2.2 "memcpy" (by decide) i hi
  rw [scratchRet_iff g.s g.s8] at hn
  rw [h.same _ (by omega)]
  exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hpre.1.2.2.2.2.1 (by decide) hi

/-- `memcpy`'s slot is apart from the frame. -/
theorem got_side (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) :
    (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 ∧ ((gotAddr "memcpy").toNat + 8 ≤ (rspOf m0).toNat - S ∨
      (rspOf m0).toNat + 8 ≤ (gotAddr "memcpy").toNat) := by
  have hnw : (gotAddr "memcpy").toNat + 8 ≤ 2 ^ 64 := (hpre.1.2.2.2.2.1.1 "memcpy" (by decide)).2.1
  exact ⟨hnw, side_of_bytes hnw (by decide) (by have := g.hS; have := g.s; omega) fun i hi h ↦
    hpre.1.2.2.2.2.2 "memcpy" (by decide) i hi ((scratchRet_iff g.s g.s8).mpr h)⟩

/-- The frame is data memory. -/
theorem Fr.mapped (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d) :
    Mapped d.dmem (frAt m0) 536 := fun i hi ↦
  h.kept _ (stack_mapped hpre (by rw [frAt_add g hi]; have := g.hS; omega)
    (by rw [frAt_add g hi]; have := g.hS; have := g.s; omega))

/-- The environment of the frame alone is well formed. -/
theorem Fr.wf (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(frAt m0, 536)] vs ret).WFRo :=
  (Env.wf_of (env := Env.ofMachine d [(frAt m0, 536)] vs ret) ⟨⟨h.mapped hpre g, by
    show (frAt m0).toNat + 536 ≤ 2 ^ 64
    rw [frAt_toNat g]; have := g.s8; have := g.s; have := g.hS; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo

/-- The environment of the frame and another region off the stack is well formed. -/
theorem Fr.wf2 (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 o d)
    {b : BitVec 64} {c : Nat} (hmap : Mapped d.dmem b c) (hnw : b.toNat + c ≤ 2 ^ 64)
    (hs : b.toNat + c ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ b.toNat)
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(frAt m0, 536), (b, c)] vs ret).WFRo :=
  (Env.wf_of (env := Env.ofMachine d [(frAt m0, 536), (b, c)] vs ret) ⟨⟨h.mapped hpre g, by
    show (frAt m0).toNat + 536 ≤ 2 ^ 64
    rw [frAt_toNat g]; have := g.s8; have := g.s; have := g.hS; omega⟩, ⟨hmap, hnw⟩, trivial⟩
    (List.pairwise_pair.mpr (by
      show (frAt m0).toNat + 536 ≤ b.toNat ∨ b.toNat + c ≤ (frAt m0).toNat
      rw [frAt_toNat g]; have := g.s; have := g.hS; omega))).toWFRo

/-! ## `keccak_f` on the frame's state -/

/-- **`keccak_f`'s precondition**, entered with RSP at the frame's base on the frame's state. -/
theorem kf_pre (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) (h : Fr S m0 0 d)
    (hrdi : reg d .rdi = frAt m0 + BitVec.ofNat 64 8) : VerifierKeccakFPre d := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hrsp : rspOf d = frAt m0 := h.rsp.trans (BitVec.add_zero _)
  have hF := frAt_toNat g
  have hF8 := frAt_add g (o := 8) (by omega)
  have hb : (rspOf d - BitVec.ofNat 64 480).toNat = (rspOf m0).toNat - 1008 := by
    rw [hrsp, rsp_sub (by omega), hF]; omega
  have htab := (hpre.2.2.2.2.2.2.2 keccakFTables (by simp)).1
  have hst : verifierKeccakFStack = 480 := rfl
  have hoff : ∀ t ∈ keccakFTables, (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 2 ^ 64 ∧
      ((Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ (Kraken.label! t.1).toBitVec.toNat) := fun t ht ↦ by
    obtain ⟨-, -, hnw, hap⟩ := htab t ht
    unfold Apart ProverAsm.Statement.stackOf at hap
    rw [rsp_sub hs] at hap
    exact ⟨hnw, by omega⟩
  refine ⟨h.df, ⟨?_, ?_, fun i hi ↦ ?_⟩, ?_, ⟨fun i hi ↦ ?_, ?_, ?_⟩, fun t ht ↦ ?_⟩
  · rw [hrsp, hF, hst]; omega
  · rw [hrsp, hF]; omega
  · rw [hst] at hi ⊢
    have hi' := toNat_add_ofNat (rspOf d - BitVec.ofNat 64 480) i (by rw [hb]; omega)
    rw [hb] at hi'
    exact h.kept _ (stack_mapped hpre (by omega) (by omega))
  · refine tablesAt_below (n := 528) htab hs (by rw [hst]; omega) (by rw [hrsp, frAt]) fun t ht i hi ↦ ?_
    obtain ⟨h1, h2⟩ := hoff t ht
    exact h.same _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  · rw [hrdi, Hasher.add_ofNat_add]
    exact h.mapped hpre g _ (by omega)
  · show (reg d .rdi).toNat + 200 ≤ 2 ^ 64
    rw [hrdi, hF8]; omega
  · show (reg d .rdi).toNat + 200 ≤ (rspOf d - BitVec.ofNat 64 480).toNat ∨
      (rspOf d - BitVec.ofNat 64 480).toNat + (480 + 8) ≤ (reg d .rdi).toNat
    rw [hrdi, hF8, hb]; omega
  · obtain ⟨-, h2⟩ := hoff t ht
    show (reg d .rdi).toNat + 200 ≤ _ ∨ _ ≤ (reg d .rdi).toNat
    rw [hrdi, hF8]; omega

omit [Kraken.Labels] in
/-- **After `keccak_f`**: RSP 8 into the frame, the state permuted, the callee-saved registers kept,
memory changed only below the frame's byte 208. -/
theorem kf_post (g : Geo S m0 bs.length) (h : Fr S m0 0 d)
    (hrdi : reg d .rdi = frAt m0 + BitVec.ofNat 64 8) {A : KeccakState}
    (hA : lanesOf (NativeRustcX64.bytesOf d.dmem (frAt m0 + BitVec.ofNat 64 8) 200) = A)
    {d' : MachineData} (hrsp : rspOf d' = rspOf d + 8#64) (hpost : VerifierKeccakFPost d d') :
    Fr S m0 8 d' ∧ St m0 d' (keccakF1600 A) ∧
      ∀ r, calleeSaved r = true → reg d' r = reg d r := by
  have hS := g.hS; have hs := g.s; have hs8 := g.s8
  have hrsp0 : rspOf d = frAt m0 := h.rsp.trans (BitVec.add_zero _)
  have hF := frAt_toNat g
  have hF8 := frAt_add g (o := 8) (by omega)
  obtain ⟨hbytes, ⟨hsame, hsaved⟩, hdf⟩ := hpost
  rw [hrdi, hA] at hbytes
  refine ⟨h.step g (by show rspOf d' = _; rw [hrsp, hrsp0]) (hsaved.1 _ rfl) (hsaved.1 _ rfl)
    (fun p hp ↦ hsame p fun hr ↦ hp ?_) hsaved.2 (hdf.trans h.df.symm), fun j hj ↦ ?_, hsaved.1⟩
  · rcases hr with hr | hr
    · rw [hrdi, NativeRustcX64.Sym.inRange_iff (by rw [hF8]; omega), hF8] at hr
      omega
    · unfold ProverAsm.Statement.stackOf at hr
      rw [show verifierKeccakFStack = 480 from rfl, hrsp0,
        NativeRustcX64.Sym.inRange_iff (by rw [rsp_sub (by omega), hF]; omega), rsp_sub (by omega),
        hF] at hr
      omega
  · have := hbytes j (by rw [length_lanesBytes]; exact hj)
    rw [Hasher.add_ofNat_add] at this
    rw [fb, this, Option.getD_some, List.getD_eq_getElem _ _ (by rw [length_lanesBytes]; exact hj)]

end

end

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
