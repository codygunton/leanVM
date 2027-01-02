module

public import ProverAsm.Layout.X64.Build.Back.BcFacts
public import ProverAsm.Layout.X64.Build.Back.JobBytes
public import ProverAsm.Layout.X64.Build.Back.BcCuts
public import ProverAsm.Contract.Commit.Layout
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Walks
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Arith
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Layout.X64.Build.Back.MemCuts
public import ProverAsm.Layout.X64.Build.Jobs.MemoryImage.Local

/-!
# The memory's columns (D4), 2126 to 2382 (x86-64): the facts

- `C4`: what holds at 2126 and stays, with the four windows as long as the memory. `I4 m`: a later memory, with the
first `m` slots of each window written.
- `C4.win_ne`, `C4.slot_ne`: the windows are pieces of `q`; their slots are different.
- `I4.move`: across writes of the frame, of `IN_TASK`, of slots from `m` on and of the stack below. `C4.done`: with
  all
slots written, the facts after the memory's fill.
- `cell_src`: the bytes of the memory's cells.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The word that slot `i` of the window `c` gets: value `c` of cell `i`. -/
def valM (a : BuildArgs) (c i : Nat) : BitVec 64 := MemoryImage.memVal a.mem (gPowers a.run.span) c i

/-- Slot `i` of the window `c`. -/
def slotM (ba : BufAddrs) (wins : Array Win) (c i : Nat) : BitVec 64 := colOf ba wins c + BitVec.ofNat 64 (8 * i)

/-- **What holds at 2126 and stays**: the ghosts `g0`, the memory `dS`. -/
structure C4 [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
    (m0 : MachineData) (κ : Nat) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
    (ba : BufAddrs) : Prop where
  κ : a.mem.len = 2 ^ κ
  base : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g0 dS
  sbuf : (g0 94, g0 95) = Q
  rows : g0 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  model : ModelAt a (g0 94).toNat wins b
  lens : ∀ c < 4, lenOf wins c = a.mem.len
  past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ dS
  lines : ∀ x ∈ blocksE g0 ba b, ∀ i < T, x ≠ lineBlock (l i)
  bufs : BufMem σ0 m0 a g0 ba b (winsB a wins) σ dS

/-- **A memory of D4** from `dS`: the first `m` slots of each window are written. -/
structure I4 [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (tb : BitVec 64)
    (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
    BitVec 64 × Nat) (σ : RtState)
      (ba : BufAddrs)
    (m : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  old : ∀ j < 264, g j = g0 j
  df : d.df = false
  past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d
  same : ∀ x ∈ blocksE g0 ba b, ∀ q, InRange x.1 x.2 q → ¬ WinB ba wins (· < 4) q → d.dmem.get? q = dS.dmem.get? q
  done : ∀ c < 4, ∀ i < m, WordAt d.dmem (slotM ba wins c i) 8 (valM a c i).toNat

end

public section

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS d d' : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {m : Nat}
  {q : BitVec 64}

/-- The memory has a cell. -/
theorem C4.pos (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) : 0 < a.mem.len := by
  rw [C.κ]; exact Nat.two_pow_pos κ

/-- **The windows are pieces of the stack `q`**, a block of the build. -/
theorem C4.stack (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) :
    (ba.q, 8 * (g0 94).toNat) ∈ ba.blocks b ∧ ba.q.toNat + 8 * (g0 94).toNat ≤ 2 ^ 64 ∧ 8 * (g0 94).toNat < 2 ^ 63 ∧
      ∀ c < 4, (wins.getD c Win.empty).off + a.mem.len ≤ (g0 94).toNat := by
  have h4 : ∀ c < 4, (wins.getD c Win.empty).off + a.mem.len ≤ (g0 94).toNat := fun c hc ↦
      C.lens c hc ▸ (win_col C.model (by omega)).2.2
  have hm : (ba.q, 8 * (g0 94).toNat) ∈ ba.blocks b :=
      List.mem_append_left _ (by rw [model_q C.model]; exact List.mem_cons_self)
  have hf := C.bufs.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hm))))
    (by have := h4 0 (by decide); have := C.pos; show 0 < 8 * _; omega)
  exact ⟨hm, hf.2.2.2.1, Nat.lt_trans (C.past.rt.1.2.1.2.2 _ hf.1).2.2.2.1 (by decide), h4⟩

/-- A slot's place in the stack. -/
theorem C4.slot (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {c i : Nat} (hc : c < 4)
    (hi : i < a.mem.len) :
    (slotM ba wins c i).toNat = ba.q.toNat + 8 * ((wins.getD c Win.empty).off + i) ∧ (slotM ba wins c i).toNat + 8 ≤ 2 ^
    64 := by
  obtain ⟨-, h1, -, h4⟩ := C.stack
  have := h4 c hc
  have e : (slotM ba wins c i).toNat = ba.q.toNat + 8 * ((wins.getD c Win.empty).off + i) := by
    unfold slotM colOf
    rw [add_ofNat_add, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), Nat.mul_add]
  exact ⟨e, by omega⟩

/-- **Different slots share no byte.** -/
theorem C4.slot_ne (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {c c' i i' : Nat} (hc : c < 4)
    (hc' : c' < 4)
    (hi : i < a.mem.len)
    (hi' : i' < a.mem.len) (hne : c ≠ c' ∨ i ≠ i') (hq : InRange (slotM ba wins c i) 8 q) :
    ¬ InRange (slotM ba wins c' i') 8 q := fun hq' ↦ by
  obtain ⟨e1, n1⟩ := C.slot hc hi
  obtain ⟨e2, n2⟩ := C.slot hc' hi'
  rw [Sym.inRange_iff n1, e1] at hq
  rw [Sym.inRange_iff n2, e2] at hq'
  have he : (wins.getD c Win.empty).off + i = (wins.getD c' Win.empty).off + i' := by omega
  by_cases h : c = c'
  · subst h
    omega
  · have k := (model_clear C.model).1 c c' h .stack ((wins.getD c Win.empty).off + i)
    exact k ⟨(win_col C.model (by omega)).2.1.symm, Nat.le_add_right _ _, by
        have := C.lens c hc; unfold lenOf at this; omega⟩
      ⟨(win_col C.model (by omega)).2.1.symm, by omega, by have := C.lens c' hc'; unfold lenOf at this; omega⟩

omit [Host] in
/-- A byte of a window is of a slot. -/
theorem col_slot {c n : Nat} (hq : InRange (colOf ba wins c) (8 * n) q) : ∃ i < n, InRange (slotM ba wins c i) 8 q := by
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  refine ⟨j / 8, by omega, ?_⟩
  have := inR (slotM ba wins c (j / 8)) (show j % 8 < 8 by omega)
  unfold slotM at this ⊢
  rwa [add_ofNat_add, Nat.div_add_mod] at this

/-- **Two windows share no byte.** -/
theorem C4.win_ne (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {c c' : Nat} (hc : c < 4)
    (hc' : c' < 4) (hne : c ≠ c')
    (hq : InRange (colOf ba wins c) (8 * a.mem.len) q) : ¬ InRange (colOf ba wins c') (8 * a.mem.len) q := fun hq' ↦ by
  obtain ⟨i, hi, h1⟩ := col_slot hq
  obtain ⟨i', hi', h2⟩ := col_slot hq'
  exact C.slot_ne hc hc' hi hi' (.inl hne) h1 h2

/-- A byte of the windows is of a slot; a slot is in them. -/
theorem C4.win_iff (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) :
    WinB ba wins (· < 4) q ↔ ∃ c < 4, ∃ i < a.mem.len, InRange (slotM ba wins c i) 8 q := by
  constructor
  · rintro ⟨c, hc, hq⟩
    rw [C.lens c hc] at hq
    exact ⟨c, hc, col_slot hq⟩
  · rintro ⟨c, hc, i, hi, hq⟩
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    refine ⟨c, hc, ?_⟩
    rw [C.lens c hc]
    unfold slotM
    rw [add_ofNat_add]
    exact inR _ (by omega)

/-- A byte of the windows: in the block of `q`, loose. -/
theorem C4.byte (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hq : WinB ba wins (· < 4) q) :
    ∃ x ∈ ba.blocks b, x ∈ blocksE g0 ba b ∧ x ∈ σ.live ∧ InRange x.1 x.2 q ∧ (σ0.own q ∨ Unm m0 q) := by
  obtain ⟨hm, -, -, h4⟩ := C.stack
  obtain ⟨c, hc, hq⟩ := hq
  rw [C.lens c hc] at hq
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have hin : InRange ba.q (8 * (g0 94).toNat) (colOf ba wins c + BitVec.ofNat 64 i) := by
    unfold colOf
    rw [add_ofNat_add]
    exact inR _ (by have := h4 c hc; omega)
  have hE : (ba.q, 8 * (g0 94).toNat) ∈ blocksE g0 ba b := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
  exact ⟨_, hm, hE, (C.bufs.byte hE hin).1, hin, (C.bufs.byte hE hin).2.1⟩

/-- **The windows' bytes were the runtime's.** -/
theorem C4.loose (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (hq : WinB ba wins (· < 4) q)
    {fr : List (BitVec 64 × Nat)} : LooseF σ0 T sc fr m0 q := by
  obtain ⟨-, -, -, -, -, ho⟩ := C.byte hq
  exact looseF_own ho

/-- A block of the build but those of the buffers holds no byte of the windows. -/
theorem C4.off (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {x : BitVec 64 × Nat}
    (hx : x ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)]) (hq : InRange x.1 x.2 q) :
    ¬ WinB ba wins (· < 4) q := fun hc ↦ by
  obtain ⟨y, hy, -, -, hin, -⟩ := C.byte hc
  exact (List.pairwise_append.1 (show ([gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)] ++ ba.blocks
      b).Pairwise BlockApart
    from C.bufs.apart)).2.2 x hx y hy q hq hin

/-- The four blocks stay. -/
theorem I4.keep4 (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I4 rt S σ0 T pool wp cell sc
    a
    tb m0 g0 dS wins b l σ ba m g
    d)
    {x : BitVec 64 × Nat} (hx : x ∈ [gbOf g0, (g0 98, 864), (g0 99, 648), (g0 173, 16 * nCols)])
    (hq : InRange x.1 x.2 q) :
    d.dmem.get? q = dS.dmem.get? q := I.same x (List.mem_append_left (ba.blocks b) hx) q hq (C.off hx hq)

/-- The start's facts at a later memory. -/
theorem I4.base (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (I : I4 rt S σ0 T pool wp cell sc
    a
    tb m0 g0 dS wins b l σ ba m g
    d) :
    BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d :=
  C.base.keep (fun j hj ↦ I.old j (by omega)) (I.df.trans C.base.base.1.symm) fun _ hq ↦ I.keep4 C (by simp) hq

/-- **The facts at the start.** -/
theorem C4.start (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) : I4 rt S σ0 T pool wp cell sc a
    tb
    m0 g0 dS wins b l σ ba 0 g0
    dS :=
  ⟨fun _ _ ↦ rfl, C.base.base.1, C.past, fun _ _ _ _ _ ↦ rfl, fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Ghosts that the facts do not read. -/
theorem I4.ghost (I : I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g d) (he : ∀ j < 264, g' j = g j) :
    I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g' d :=
  ⟨fun j hj ↦ (he j hj).trans (I.old j hj), I.df, I.past, I.same, I.done⟩

/-- **Across writes** of the frame, of `IN_TASK`, of slots from `m` on and of the stack below. -/
theorem I4.move (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C4 Q rt S σ0 T pool wp
    cell sc a cd tb m0 κ g0 dS wins
    b l σ ba)
    (I : I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m g d) (hm : m ≤ a.mem.len) (he : ∀ j < 264, g' j = g
    j) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      (∃ c < 4, ∃ i, m ≤ i ∧ i < a.mem.len ∧ InRange (slotM ba wins c i) 8 q) ∨ scratchRet m0 S q) :
          I4 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b
        l σ ba m g' d' := by
  have lo : ∀ {q}, σ0.own q ∨ Unm m0 q → W q → ∃ c < 4, ∃ i, m ≤ i ∧ i < a.mem.len ∧ InRange (slotM ba wins c i) 8 q :=
      fun hq hw ↦ by
    have hl := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T) hq)
    rcases hW _ hw with hx | hx | hx | hx
    · exact absurd hx hl.1
    · exact absurd hx hl.2.1
    · exact hx
    · exact absurd hx hl.2.2
  refine ⟨fun j hj ↦ (he j hj).trans (I.old j hj), hdf.trans I.df, I.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦
      h.elim) hk hs fun q hq ↦ ?_,
    fun x hx q hq hn ↦ (hs q fun hw ↦ hn ?_).trans (I.same x hx q hq hn), fun c hc i hi ↦
        (I.done c hc i hi).of_agree fun j hj ↦ ?_⟩
  · rcases hW q hq with hx | hx | ⟨c, hc, i, -, hi, hx⟩ | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · obtain ⟨x, -, -, h2, h3, h4⟩ := C.byte (C.win_iff.2 ⟨c, hc, i, hi, hx⟩)
      exact .inr (.inr (.inr (.inr ⟨x, h2, h3, looseF_own h4⟩)))
    · exact .inr (.inr (.inl hx))
  · obtain ⟨c, hc, i, -, hi, hx⟩ := lo (C.bufs.byte hx hq).2.1 hw
    exact C.win_iff.2 ⟨c, hc, i, hi, hx⟩
  · have hin := inR (slotM ba wins c i) hj
    obtain ⟨x, -, -, -, -, h4⟩ := C.byte (C.win_iff.2 ⟨c, hc, i, by omega, hin⟩)
    refine hs _ fun hw ↦ ?_
    obtain ⟨c', hc', i', h1, h2, hx⟩ := lo h4 hw
    exact C.slot_ne hc hc' (by omega) h2 (.inr (by omega)) hin hx

/-- **All slots written**: the facts after the memory's fill, for a later runtime `σ'` with the lines `l'`. -/
theorem C4.done (C : C4 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (he : ∀ j < 264, g j = g0 j)
    (hdf : d.df = false) {σ' : RtState}
    {l' : Nat → BitVec 64 × Nat} (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' (freed1 a)
    (fun _ ↦ False) σ' d)
    (hlv : ∀ x ∈ blocksE g0 ba b, 0 < x.2 → x ∈ σ'.live) (hln : ∀ x ∈ blocksE g0 ba b, ∀ i < T, x ≠ lineBlock (l' i))
    (hs : ∀ x ∈ blocksE g0 ba b, ∀ q, InRange x.1 x.2 q → ¬ WinB ba wins (· < 4) q → d.dmem.get? q = dS.dmem.get? q)
    (hw : ∀ c < 4, ∀ i < a.mem.len, WordAt d.dmem (slotM ba wins c i) 8 (valM a c i).toNat) :
    C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g d wins b l' σ' ba := by
  have hB : BaseK T cd a tb (tb + addrOf inTaskDtpoffLabel) m0 g d := C.base.keep (fun j hj ↦ he j (by omega))
      (hdf.trans C.base.base.1.symm)
    fun q hq ↦ hs _ (List.mem_append_left (ba.blocks b) (show gbOf g0 ∈ [gbOf g0, (g0 98, 864), (g0 99, 648),
        (g0 173, 16 * nCols)] by simp)) q hq
      (C.off (by simp) hq)
  refine ⟨C.κ, hB, by rw [he 94 (by decide), he 95 (by decide)]; exact C.sbuf,
    (he 214 (by decide)).trans C.rows, by rw [he 94 (by decide)]; exact C.model, C.lens, P, fun x hx ↦
      hln x ?_, ?_⟩
  · unfold blocksE gbOf at hx ⊢
    rwa [he 22 (by decide), he 26 (by decide), he 98 (by decide), he 99 (by decide), he 173 (by decide)] at hx
  · exact mem_done C.κ C.model C.bufs P.rt.1.2.1 hlv (fun j hj ↦ he j (by omega)) hs hw

/-! ## The memory's bytes -/

omit [Host] in
/-- A page of the memory and the pages' addresses are blocks that the build gives back at its end. -/
theorem pages_taken {p : Nat} (hp : p < a.mem.pages.size) (hb : a.mem.pages.size ≤ a.pagesCap) :
    (a.pages p, 32 * 2 ^ 16) ∈ a.taken ∧ (a.pagesBuf, 8 * a.pagesCap) ∈ a.taken := by
  unfold BuildArgs.taken
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
  rw [ite_eq_right (by omega)]
  exact List.mem_singleton_self _

/-- The bytes that the fill reads of the memory: the execution's first 32, the pages' addresses, the pages, the
unwritten cell. -/
@[expose] def cellReads (a : BuildArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(proveBuildLoc.exec m0, 32), (a.pagesBuf, 8 * a.mem.pages.size), (addrOf unwrittenCellLabel, 32)] ++
    (List.range a.mem.pages.size).map fun p ↦ (a.pages p, 32 * 2 ^ 16)

/-- The unwritten cell at the start. -/
theorem unwritten_at (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    BytesAt m0.dmem (addrOf unwrittenCellLabel)
    (List.replicate 32 0) :=
  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (unwrittenCellLabel, List.replicate 32 0) (by
      simp [buildTables, unwrittenCellTables])).1.1

/-- **They are as at the start**, bytes that a job may use. -/
theorem cell_src (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d)
    (hq : InRegions (cellReads a m0) q) :
    SrcByte S σ0 T pool wp cell tb sc m0 l σ d q ∧ (m0.dmem.get? q).isSome := by
  obtain ⟨⟨-, -, ⟨cap, c0, -, -, c3⟩, -, -⟩, hc0, -⟩ := h.args.1
  have hcap : a.mem.pages.size ≤ a.pagesCap := (wordOf_usizeAt c0).symm.trans (wordOf_usizeAt hc0) ▸ c3.1
  have lv : ∀ {x : BitVec 64 × Nat}, x ∈ a.taken → InRange x.1 x.2 q → (m0.dmem.get? q).isSome := fun hx hq ↦
    BarFix.mapped (h.rtPre.2.2.1.2.2 _ (taken_live h hx)).1 hq
  have tl : ∀ {x : BitVec 64 × Nat}, x ∈ a.taken → x ∈ srcL a m0 := fun hx ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  -- the steps' buffer is apart from the memory's blocks
  have nb : ∀ {x : BitVec 64 × Nat}, x ∈ (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
      (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) → InRange x.1 x.2 q → ¬ InRegions (freed1 a) q :=
          fun {x} hx hq ⟨y, hy, hin⟩ ↦
        by
    have hpt := (List.pairwise_append.1 (List.pairwise_append.1 h.front_pw).1).2.1
    unfold BuildArgs.taken at hpt
    have hxt : x ∈ a.taken := List.mem_append_left _ (List.mem_append_left _ hx)
    have hyt : y ∈ a.taken := List.mem_append_right _ hy
    exact Fragment.not_apart (h.rtPre.2.2.1.2.2 _ (taken_live h hxt)).2.1 (h.rtPre.2.2.1.2.2 _ (taken_live h hyt)).2.1
        hq hin
      ((List.pairwise_append.1 hpt).2.2 x (List.mem_append_left _ hx) y hy)
  obtain ⟨r, hr, hq⟩ := hq
  simp only [cellReads, List.cons_append, List.nil_append, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | rfl | ⟨p, hp, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    have hin : InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 i) := inR _ (by omega)
    have hm := execAt_mapped h.args.1 i (by omega)
    exact ⟨src_byte h hS8 P (r := (proveBuildLoc.exec m0, 296)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self)))
      hin hm (arg_nfr h P.sub (List.mem_append_left _ List.mem_cons_self) hin), hm⟩
  · have h0 : 0 < a.mem.pages.size := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hq
      exact absurd hq (Nat.not_lt_zero _)
    have hm := (pages_taken h0 hcap).2
    have hin : InRange a.pagesBuf (8 * a.pagesCap) q := Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 8 hcap)
    have hms := lv hm hin
    exact ⟨src_byte h hS8 P (tl hm) hin hms (nb (x := (a.pagesBuf, 8 * a.pagesCap)) (List.mem_append_right _ (by
      rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _)) hin), hms⟩
  · have hm : (addrOf unwrittenCellLabel, 32) ∈ buildTabs :=
      List.mem_append_left _ (List.mem_map.2 ⟨(unwrittenCellLabel, List.replicate 32 0),
      by simp [buildTables, unwrittenCellTables], rfl⟩)
    have hms : (m0.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      have := unwritten_at h i (by simpa using hi)
      exact this ▸ rfl
    refine ⟨src_byte h hS8 P (List.mem_append_right _ hm) hq hms fun ⟨y, hy, hin⟩ ↦ ?_, hms⟩
    have hyt : y ∈ a.taken := P.sub y hy
    have hro := List.mem_append_right
      (ProverAsm.Statement.vtableRegions buildVtables ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel]) (tab_rod hm)
    exact Fragment.not_apart (h.regions.2.1 _ hro).1.1 (h.rtPre.2.2.1.2.2 _ (taken_live h hyt)).2.1 hq hin
      (h.regions.2.2 _ hro y (List.mem_append_left _ (List.mem_append_right _ hyt)))
  · have hm := (pages_taken hp hcap).1
    have hms := lv hm hq
    exact ⟨src_byte h hS8 P (tl hm) hq hms (nb (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))
        hq), hms⟩

omit [Host] in
/-- The memory's cells in a memory with the same bytes of them. -/
theorem cellsAt_agree {d0 d1 : DataMem} {e pb : BitVec 64} {mem : Memory} {pages : Nat → BitVec 64}
    (h : CellsAt d0 e mem pages pb)
    (h1 : ∀ i < 32, d1.get? (e + BitVec.ofNat 64 i) = d0.get? (e + BitVec.ofNat 64 i))
    (h2 : ∀ i < 8 * mem.pages.size, d1.get? (pb + BitVec.ofNat 64 i) = d0.get? (pb + BitVec.ofNat 64 i))
    (h3 : ∀ p < mem.pages.size, ∀ i < 32 * 2 ^ 16, d1.get? (pages p + BitVec.ofNat 64 i) = d0.get?
    (pages p + BitVec.ofNat 64 i)) :
    CellsAt d1 e mem pages pb := by
  obtain ⟨c1, c2, ⟨cap, v0, v1, v2, v3⟩, c4, c5⟩ := h
  have us : ∀ {b : BitVec 64} {n : Nat}, (∀ i < n, d1.get? (b + BitVec.ofNat 64 i) = d0.get? (b + BitVec.ofNat 64 i)) →
      ∀ {o v : Nat}, o + 8 ≤ n →
      UsizeAt d0 (off b o) v → UsizeAt d1 (off b o) v := fun hb o v ho hv ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i
          hi ↦ by
    rw [off, add_ofNat_add]
    exact hb _ (by omega)
  refine ⟨c1, us h1 (by decide) c2, ⟨cap, ProverAsm.Bus.X64.UsizeAt.of_eq v0 fun i hi ↦ h1 i (by omega), us h1 (by
      decide) v1, us h1 (by decide) v2,
    v3⟩, c4,
    fun p hp ↦ ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := c5 p hp
  refine ⟨p1, us h2 (by omega) p2, p3, p4, fun i hi ↦ ?_⟩
  obtain ⟨q1, q2⟩ := p5 i hi
  have hl : (mem.pages[p].getD i Cell.unwritten).word.toBytes.length = 24 := by
    simp [E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine ⟨fun j hj ↦ (?_ : _ = _).trans (q1 j hj), q2.of_agree fun j hj ↦ ?_⟩
  · rw [off, add_ofNat_add]
    exact h3 p hp _ (by omega)
  · rw [off, off, add_ofNat_add, add_ofNat_add]
    exact h3 p hp _ (by omega)

/-- **The memory's cells** later: the execution's pointer to them, the pages, and the unwritten cell. -/
theorem cells_at (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l (freed1 a) (fun _ ↦ False) σ d) :
    CellsAt d.dmem (proveBuildLoc.exec m0) a.mem a.pages a.pagesBuf ∧ BytesAt d.dmem (addrOf unwrittenCellLabel)
        (List.replicate 32 0) := by
  have sm : ∀ {r : BitVec 64 × Nat}, r ∈ cellReads a m0 → ∀ i < r.2, d.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
    fun hr i hi ↦ (cell_src h hS8 P ⟨_, hr, inR _ hi⟩).1.same
  refine ⟨cellsAt_agree h.args.1.1 (sm (r := (proveBuildLoc.exec m0, 32)) (by simp [cellReads]))
    (sm (r := (a.pagesBuf, 8 * a.mem.pages.size)) (by simp [cellReads])) fun p hp ↦ sm (r := (a.pages p, 32 * 2 ^ 16))
      (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hp, rfl⟩)), fun i hi ↦ ?_⟩
  have hi' : i < 32 := by rwa [List.length_replicate] at hi
  exact (sm (r := (addrOf unwrittenCellLabel, 32)) (by simp [cellReads]) i hi').trans (unwritten_at h i hi)

end

end

#guard_axioms I4.move
#guard_axioms C4.done
#guard_axioms cells_at

end ProverAsm.Layout.X64.Build.Back
