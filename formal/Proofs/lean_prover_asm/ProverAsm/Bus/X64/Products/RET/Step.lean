module

public import ProverAsm.Bus.X64.Products.R.Exit
public import ProverAsm.Bus.X64.Products.R.Call
public import ProverAsm.Bus.X64.Products.RET.Walks

/-!
# `gkr::prove_products_with`: `RET`, from `res` to the return

At `res` (`PRes`) the leaf stores the result (`resultAt`) and calls the layers' drop glue; at
`RET.dg`, `RET.f1`, `RET.f2` a leaf frees clone `0`, `1`, `2` of the `ones` or skips it for an
empty `ones`; at `RET.f3` the function returns. The cuts after the drop carry `PRet`: the result,
the run, the runtime, the pool, the `ProverState`, the point's block and the clones still to free,
apart from each other (`Sep`).

- `std_not_heap`: a standard cut's regions miss the heap of a call (`RtMem`, the blocks it may free);
- `ResAt.keep`, `PtBlk.keep`, `Sep.keep`: the result, the point's block and `Sep` across writes;
- `clone_skip`, `clone_free`: a clone's leaf, `PRet i` to `PRet (i + 1)`;
- `ret_exit`: the return, `ProductsPost`.
-/

namespace ProverAsm.Bus.X64.Products.R

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- Tree `t`'s clone's block: the block at ghost `E.blkG t`, 16 bytes a run of the `ones`. -/
abbrev cloneB (a : ProductsArgs) (g : Nat → BitVec 64) (t : Fin 3) : BitVec 64 × Nat :=
  (g (E.blkG t), 16 * (a.leaves t).ones.length)

/-- `b` is none of the clones from `i` on, those `RET` still frees. -/
def NotClone (a : ProductsArgs) (g : Nat → BitVec 64) (i : Nat) (b : BitVec 64 × Nat) : Prop :=
  ∀ t : Fin 3, i ≤ t.val → (a.leaves t).ones ≠ [] → b ≠ cloneB a g t

/-- **The point's block** (capacity `cap`, pointer `p`) at the runtime's `σ`: none for capacity `0`,
else live and handed out during the call. -/
def PtBlk (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs)
    (cap p : BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  cap = 0 ∨ (p, 24 * cap.toNat) ∈ σ.live ∧ Handed S σ0 σ (a.freed T sc) m0 d p (24 * cap.toNat)

/-- **The clones from `i` on apart from what `RET` keeps**: the point's block, the `ProverState`'s
blocks (for the proof's `Vec` its header names), the workers' current lines (as their `SCRATCH` cells
name them), and each other. -/
structure Sep (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  pt : g 150 ≠ 0 → NotClone a g i (g 151, 24 * (g 150).toNat)
  ps : ∀ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat →
    WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat →
    ∀ c ∈ ({ a.ps.heap with proof := h } : TranscriptTier.PsHeap).blocks, NotClone a g i c
  line : ∀ j < T, ∀ cap (q : BitVec 64), WordAt d.dmem (scratchCell (sc.tbs j) sc.off + 8#64) 8 cap →
    WordAt d.dmem (scratchCell (sc.tbs j) sc.off + 16#64) 8 q.toNat → 0 < cap → NotClone a g i (lineBlock (q, cap))
  clone : ∀ t t' : Fin 3, i ≤ t.val → i ≤ t'.val → (a.leaves t).ones ≠ [] → (a.leaves t').ones ≠ [] →
    cloneB a g t = cloneB a g t' → t = t'

/-- **The result** at the entry's RDI: the point (capacity ghost 150, pointer ghost 151) and the values. -/
def ResAt (m0 : MachineData) (s : GkrState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ProductsAt d.dmem (reg m0 .rdi) (g 151) s.point s.values ∧ UsizeAt d.dmem (reg m0 .rdi) (g 150).toNat

/-- **At `RET`'s cuts after the drop** (`dg`, `f1`, `f2`, `f3`), the clones from `i` on still to free:
`Base`, `IN_TASK`'s address, the `Leaves`' ghosts, the run done at the walk's state `s`, the result;
at the runtime's `σ` the live blocks the call may not take kept, the pool ready, the clones from `i`
on, the `ProverState`, the point's block; the clones apart from what `RET` keeps (`Sep`). -/
structure PRet [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (s : GkrState) (sp : Sponge)
    (bytes : List UInt8) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  task : g taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel
  ones : OnesG a g
  run : transcriptRun (productsA a.D a.P) a.ps.sponge = some ((s.point, s.values), sp, bytes)
  res : ResAt m0 s g d
  sep : Sep m0 T sc a i g d
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem ∧
    (∀ t : Fin 3, i ≤ t.val → E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d ∧
    PtBlk S σ0 m0 T sc a (g 150) (g 151) σ d

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A standard cut's regions** (born only the local area and the return slot) **miss the heap of a
call**: memory a call may change at the entry or a block it may free. -/
theorem std_not_heap (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) (hborn : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (htask : (A.regions g)[24]? = some (g taskG, 1)) {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    (hgt : g taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) {r : Nat} (hr : r < 25) {b : BitVec 64} {n : Nat}
    (hbr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(RtMem σ0 T sc.lines m0.dmem (b + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (b + BitVec.ofNat 64 i)) := by
  intro hx
  have heapy : Heapy σ0 m0 T sc a (b + BitVec.ofNat 64 i) := by
    rcases hx with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (line_blocks h)))
    · exact .inr (.inr (.inl (freed_regions h)))
  rcases Nat.lt_or_ge r 24 with hr24 | hr24
  · by_cases h89 : r = 8 ∨ r = 9
    · exact stack_not_heapy hpre hS hAs hA.fixed hA.p.1 (.inr h89) hbr hi heapy
    · have hnb : r ∉ A.born := fun h' => h89 (hborn r h')
      obtain ⟨hmap, -⟩ := Std.old hpre hS hAs (fun r' hr' => (hborn r' hr').elim (fun h => .inl h)
        fun h => .inr (.inl h)) hA hr24 hbr hi
      rcases rtMem_out (List.Subset.refl _) hx with h | h
      · exact hA.outer r b n hbr hnb i hi h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmap
        cases hmap
  · obtain rfl : r = 24 := by omega
    have e : (A.envAt k g st.data).regions[24]? = some (g taskG, 1) := htask
    rw [e] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    obtain rfl : i = 0 := by omega
    rw [hgt, BitVec.add_zero] at heapy
    exact task_not_heapy hpre heapy

omit [Host] in
/-- **The result across writes** that miss its 96 bytes and the point's bytes. -/
theorem ResAt.keep {s : GkrState} {g : Nat → BitVec 64} {d d' : MachineData} (h : ResAt m0 s g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hres : ∀ i < 96, ¬R (reg m0 .rdi + BitVec.ofNat 64 i))
    (hpt : ∀ i < 24 * s.point.length, ¬R (g 151 + BitVec.ofNat 64 i)) : ResAt m0 s g d' := by
  obtain ⟨⟨⟨⟨cap, h0, h8, h16, hle, hcap, hnz, hal⟩, hes⟩, hvs, hv3⟩, hu⟩ := h
  have hr : ∀ o, o + 8 ≤ 96 → ∀ i < 8, ¬R (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [addr_add]; exact hres _ (by omega)
  refine ⟨⟨⟨⟨cap, UsizeAt.keep h0 hs fun i hi => hres i (by omega), UsizeAt.keep h8 hs (hr 8 (by omega)),
    UsizeAt.keep h16 hs (hr 16 (by omega)), hle, hcap, hnz, hal⟩, EsAt.keep hes hs hpt⟩,
    EsAt.keep hvs hs fun i hi => ?_, hv3⟩, UsizeAt.keep hu hs fun i hi => hres i (by omega)⟩
  rw [hv3] at hi
  rw [addr_add]
  exact hres _ (by omega)

omit [Host] in
/-- **`Sep` across writes** that miss the proof's header and the `SCRATCH` cells' words, under ghosts
that keep the point's and the clones'. -/
theorem Sep.keep {i : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : Sep m0 T sc a i g d)
    (hg : ∀ j, (j = 150 ∨ j = 151 ∨ ∃ t, j = E.blkG t) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hhdr : ∀ i < 16, ¬R (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (hcell : ∀ j < T, ∀ o, 8 ≤ o → o < 24 → ¬R (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o)) :
    Sep m0 T sc a i g' d' := by
  have hs' : SameOutside d'.dmem d.dmem R := fun q hq => (hs q hq).symm
  have hc : ∀ t, cloneB a g' t = cloneB a g t := fun t => by
    simp only [cloneB, hg _ (.inr (.inr ⟨t, rfl⟩))]
  have hnc : ∀ b, NotClone a g i b → NotClone a g' i b := fun b hb t ht hn => by rw [hc]; exact hb t ht hn
  refine ⟨fun h0 => ?_, fun hv w0 w8 c hc' => hnc _ (h.ps hv ?_ ?_ c hc'),
    fun j hj cap q w8 w16 hcap => hnc _ (h.line j hj cap q ?_ ?_ hcap),
    fun t t' ht ht' hn hn' e => h.clone t t' ht ht' hn hn' (by rw [← hc t, ← hc t']; exact e)⟩
  · rw [hg 150 (.inl rfl)] at h0
    rw [hg 150 (.inl rfl), hg 151 (.inr (.inl rfl))]
    exact hnc _ (h.pt h0)
  · exact ProverAsm.Transcript.X64Tier.WordAt.keep w0 hs' fun i hi => by rw [addr_add]; exact hhdr i (by omega)
  · exact ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega)
  · exact ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun o ho => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]; exact hcell j hj _ (by omega) (by omega)
  · exact ProverAsm.Transcript.X64Tier.WordAt.keep w16 hs' fun o ho => by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]; exact hcell j hj _ (by omega) (by omega)

omit [Host] in
/-- `Sep` for fewer clones. -/
theorem Sep.mono {i i' : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : Sep m0 T sc a i g d) (hi : i ≤ i') :
    Sep m0 T sc a i' g d :=
  ⟨fun h0 t ht => h.pt h0 t (by omega), fun hv w0 w8 c hc t ht => h.ps hv w0 w8 c hc t (by omega),
    fun j hj cap q w8 w16 hcap t ht => h.line j hj cap q w8 w16 hcap t (by omega),
    fun t t' ht ht' => h.clone t t' (by omega) (by omega)⟩

omit [Host] in
/-- Two live blocks that differ are apart (`LiveDisjoint`). -/
theorem live_apart {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) : Apart b.1 b.2 c.1 c.2 := by
  have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
  exact hla.2.1.forall hb hc hne

omit [Host] in
/-- A byte of a live block is in no other live block. -/
theorem live_not_in {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat}
    (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) {x : BitVec 64} (hx : InRange c.1 c.2 x) :
    ¬InRange b.1 b.2 x := fun h =>
  not_both (hla.2.2 b hb).2.1 (hla.2.2 c hc).2.1 (live_apart hla hb hc hne) h hx

omit [Host] in
/-- **A byte of the point** (the first `24 len` bytes from its pointer) is in its block, live and
handed out during the call. -/
theorem ResAt.pt {s : GkrState} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hr : ResAt m0 s g d)
    (hp : PtBlk S σ0 m0 T sc a (g 150) (g 151) σ d) {i : Nat} (hi : i < 24 * s.point.length) :
    g 150 ≠ 0 ∧ (g 151, 24 * (g 150).toNat) ∈ σ.live ∧
      Handed S σ0 σ (a.freed T sc) m0 d (g 151) (24 * (g 150).toNat) ∧ i < 24 * (g 150).toNat := by
  obtain ⟨⟨⟨⟨cap, h0, -, -, hle, -⟩, -⟩, -⟩, hu⟩ := hr
  obtain rfl := UsizeAt.unique h0 hu
  rcases hp with h0' | ⟨hl, hh⟩
  · rw [h0', show (0 : BitVec 64).toNat = 0 from rfl] at hle
    omega
  · refine ⟨fun e => ?_, hl, hh, by omega⟩
    rw [e, show (0 : BitVec 64).toNat = 0 from rfl] at hle
    omega

/-- **The result's 96 bytes** miss the heap of a call (memory a call may change at the entry, the
blocks it may free) and are data memory at the entry. -/
theorem res_not_heap (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {i : Nat} (hi : i < 96) :
    ¬(RtMem σ0 T sc.lines m0.dmem (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (reg m0 .rdi + BitVec.ofNat 64 i)) ∧
    ¬scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
  have hR : InRegions (a.regions m0) (reg m0 .rdi + BitVec.ofNat 64 i) := ⟨_, res_mem, inRange_add_self hi⟩
  refine ⟨fun h => h.elim (regions_not_rtMem hpre hR) ((res_apart hpre).2 i hi), regions_not_stack hpre hR,
    hpre.2.2.2.2.1 i hi⟩

/-- **`PRet` across writes to the stack**, under ghosts that keep its own. -/
theorem PRet.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {s : GkrState}
    {sp : Sponge} {bytes : List UInt8} {i : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PRet rt S σ0 m0 T pool wp cell sc a s sp bytes i g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = taskG ∨ j = 150 ∨ j = 151 ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PRet rt S σ0 m0 T pool wp cell sc a s sp bytes i g' d' := by
  obtain ⟨σ, hrt, hlive, hpool, hcl, hps, hpt⟩ := h.rt
  have h150 := hg 150 (.inr (.inl rfl))
  have h151 := hg 151 (.inr (.inr (.inl rfl)))
  have hrt' := hrt.frame hs hk (fun x hx ho => rtMemT_not_stack hpre (hrt.2.2 x ho) (hR x hx))
    fun l hl i hi hr => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ hr)
  have hres : ResAt m0 s g' d := by unfold ResAt; rw [h150, h151]; exact h.res
  refine ⟨hb, by rw [hg taskG (.inl rfl)]; exact h.task,
    h.ones.keep fun j h1 h2 => hg j (.inr (.inr (.inr (.inr ⟨h1, h2⟩)))), h.run,
    hres.keep hs (fun i hi hr => (res_not_heap hpre hi).2.1 (hR _ hr)) fun i hi hr => ?_,
    h.sep.keep (fun j hj => hg j (.inr (hj.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h))))) hs
      (psHdr_not hpre fun x hr => .inl (hR x hr))
      (fun j hj o _ ho hr => PoolFoot.not_stack hpre (hR _ hr)
        (.inr (.inr (.inr (.inr ⟨j, hj, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩))))),
    σ, hrt', hlive, PoolNow.stack hpre hpool hk hs hR hrt'.2.1, fun t ht => ?_, PsAt.stack hpre hps hs hk hR, ?_⟩
  · rw [h151] at hr
    obtain ⟨-, -, hh, hi'⟩ := h.res.pt hpt hi
    exact (hh.2.2 i hi').2.2 (hR _ hr)
  · rw [hg _ (.inr (.inr (.inr (.inl ⟨t, rfl⟩))))]
    exact (hcl t ht).keep hk hs (fun x hx _ _ hr => new_not_stack hpre hx (hR x hr)) (fun q hq => hq)
      hrt'.2.1.1.1
  · rw [h150, h151]
    exact hpt.imp_right fun ⟨hl, hh⟩ => ⟨hl, fun i hi => hk _ (hh.1 i hi), hh.2.1, hh.2.2⟩

omit [Host] in
/-- `PRet` with fewer clones still to free. -/
theorem PRet.mono {s : GkrState} {sp : Sponge} {bytes : List UInt8} {i i' : Nat} {g : Nat → BitVec 64}
    {d : MachineData} [Kraken.Labels] (h : PRet rt S σ0 m0 T pool wp cell sc a s sp bytes i g d) (hi : i ≤ i') :
    PRet rt S σ0 m0 T pool wp cell sc a s sp bytes i' g d :=
  let ⟨σ, h1, h2, h3, h4, h5, h6⟩ := h.rt
  ⟨h.base, h.task, h.ones, h.run, h.res, h.sep.mono hi, σ, h1, h2, h3, fun t ht => h4 t (by omega), h5, h6⟩

omit [Host] in
/-- The ghosts after a leaf that sets none. -/
theorem gOf_nil' [Kraken.Labels] (env : Env) (j : Nat) : gOf [] env j = env.vars j := by
  simp [gOf, sv, Sym.eval]

omit [Host] in
/-- A clone's test: its `ones`' length (ghost `420 + t`) zero, its `ones` empty. -/
theorem ones_test [Kraken.Labels] {g : Nat → BitVec 64} (hones : OnesG a g) (t : Fin 3) {env : Env} (he : env.vars = g)
    {b : Bool} (hcond : (SBool.cmp .eq .W64 (.var (420 + t.val)) (.lit 0)).eval env = b) :
    ((a.leaves t).ones = [] ↔ b = true) := by
  have hl := (hones.1 t).1
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, he] at hcond
  subst hcond
  rw [beq_iff_eq, ← List.length_eq_zero_iff, ← hl]
  constructor
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  · intro h; rw [h]; rfl

/-- **A clone's skip** (`dg → f1`, `f1 → f2`, `f2 → f3`, taken for an empty `ones`): `PRet` with one
clone fewer. -/
theorem clone_skip (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1))
    (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hBd : (24, 0, 1) ∈ B.dirty) (hAl : A.rs.length = 25) (hBa : B.aliases.tail = [])
    (hBb : B.bounds.drop 17 = []) (hBl : B.rs.length = 25)
    {t : Fin 3} {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell sc a s sp bytes t.val g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hw : writesWithin Sy R.stk = true) (hok : edgeOk2 [] A B 25 Sy RET.lims = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell sc a s sp bytes (t.val + 1) g d)
      (gOf [] (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hp := hA.p.2
  let env := A.envAt k g st.data
  have hg : ∀ j, gOf [] env j = g j := fun j => gOf_nil' env j
  have hso := hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env R.stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hA.fixed hb (by decide) h
  have hb' : Base m0 (gOf [] env) st'.data := Base.next (fun j _ => hg j) hb (hm.df.trans hb.df)
  have hp' := hp.stack hpre hb' (fun j _ => hg j) hso hk hR
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_) (fresh2_none (by omega))
    (fun q hq => by rw [hBa] at hq; cases hq) (fun q hq => by rw [hBb] at hq; cases hq) ?_
  · rw [hAd] at hq
    simp only [RET.lims, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inr fun x h => .inl (task_dirty (hAt g) (hBt _) hBd (hg taskG) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  · -- the clone `t` is none (`hcond`): `PRet` from `t + 1`
    exact hp'.mono (Nat.le_succ _)

/-- **A clone's `free`** (`dg → f1`, `f1 → f2`, `f2 → f3` for a nonempty `ones`, `hcond`): the
runtime takes clone `t`'s block back (`FreeSpec`); every other block `RET` keeps differs from it
(`Sep`), so stays live and apart from it: `PRet` with one clone fewer. -/
theorem clone_free (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1))
    (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hBd : (24, 0, 1) ∈ B.dirty) (hAl : A.rs.length = 25) (hAb : A.born = [8, 9]) (hBa : B.aliases.tail = [])
    (hBb : B.bounds.drop 17 = []) (hBl : B.rs.length = 25)
    {t : Fin 3} {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell sc a s sp bytes t.val g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hw : writesWithin Sy R.stk = true) (hrsp : Sy.reg .rsp = some (.ptr 8 (-8)))
    (hrdi : Sy.reg .rdi = some (.var (E.blkG t))) (hok : callOk2 [] [] [] A B 25 Sy RET.lims [] [] = true)
    (hcond : (SBool.cmp .eq .W64 (.var (420 + t.val)) (.lit 0)).eval (A.envAt k g st.data) = false) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell sc a s sp bytes (t.val + 1) g d)
      (gC [] [] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  have hb := hA.p.1
  have hfx := hA.fixed
  let env := A.envAt k g st.data
  have hne : (a.leaves t).ones ≠ [] := fun h => absurd ((ones_test hA.p.2.ones t rfl hcond).mp h) (by decide)
  have hl := hb.loc
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAs hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf hw
  have hR1 : ∀ x, InLim env R.stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hfx hb (by decide) h
  have hb1 : Base m0 g st1.data := ⟨hm.df.trans hb.df, hb.loc, hb.ret⟩
  have hp1 := hA.p.2.stack hpre hb1 (fun _ _ => rfl) hso1 hk1 hR1
  obtain ⟨σ, hrt, hlive, hpool, hcl, hps, hpt⟩ := hp1.rt
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratch st1.data Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hr (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the clone: live, handed out during the call -/
  rcases hcl t le_rfl with ⟨h0, -⟩ | ⟨-, hlv, ⟨hmp, hnw, hbn⟩, -⟩
  · exact absurd h0 hne
  have hpos : 0 < 16 * (a.leaves t).ones.length := by
    have := List.length_pos_iff.mpr hne
    omega
  have hrdi' : reg st1.data .rdi = g (E.blkG t) := hm.regs .rdi _ hrdi
  have hE : ∀ x, InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) x →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rcases (hbn i hi).1 with h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
  refine pcall hpre hS hAs hBs hA hm hpc (hfree σ (16 * (a.leaves t).ones.length))
    ⟨⟨callee_rtPreM hpre hSr hl hr hk0 hrt, .inr ⟨by rw [hrdi']; exact hlv, by rw [hrdi']; exact hmp,
      by rw [hrdi']; exact hnw⟩⟩, hm.df.trans hb.df⟩
    (σ := []) (res := []) (resM := []) (p := 25) (lim := RET.lims) (clim := []) hok (by decide) (by decide)
    (fun q hq => ?_)
    (Rc := fun x => RtFoot σ Sr st1.data x ∨ InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) x)
    fun st2 ⟨⟨σ', hcase⟩, hdf2⟩ => ?_
  · rw [hAd] at hq
    simp only [RET.lims, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inr fun x h st2 => .inl (task_dirty (hAt g) (hBt _) hBd (gOf_nil' env taskG) h)
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr fun x ⟨q, hq, b, sz, hrb, _⟩ => by
        obtain rfl := List.mem_singleton.mp hq
        exact absurd (regions_lt (B := A) hrb) (by rw [hAl]; decide)
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hlv'⟩
  · exact absurd (hrdi' ▸ h0) (hla.2.2 _ hlv).2.2.1
  rw [hrdi'] at hpost hlv'
  have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(RtFoot σ Sr st1.data (b + BitVec.ofNat 64 i) ∨
        InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) (b + BitVec.ofNat 64 i)) := by
    intro r b n hbr i hi h
    have hr25 : r < 25 := hAl ▸ regions_lt (B := A) hbr
    rcases h with h | h
    · exact BL.rt_apart hpre hS hSr hAs (fun r hr => by rw [hAb] at hr; simp at hr; omega) (hAt g) hA hp1.task hk1 hr
        hrt (fun r hr b n hbr => absurd (regions_lt (B := A) hbr) (by omega)) r b n hbr i hi h
    · exact std_not_heap hpre hS hAs (fun r hr => by rw [hAb] at hr; simpa using hr) (hAt g) hA hp1.task hr25 hbr hi
        (hE _ h)
  obtain ⟨hce, hrt2⟩ := rt_callEffE hpre hSr hA hm hr (List.Subset.refl _) hrt hpost
    (E := InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length)) hE (clim := []) (fun _ h => .inr h)
    (fun x h _ => hE x h) (.erase hlv') hap (B := B) (p := 25) (g' := gC [] [] [] env st2.data)
  have hg2 : ∀ j, gC [] [] [] env st2.data j = g j := fun j => by simp [gC]; rfl
  have hso2 := hpost.2.2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hW : ∀ y, ¬σ.own y → ¬scratchRet m0 S y → ¬InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) y →
      (st1.data.dmem.get? y).isSome →
      ¬(σ.own y ∨ scratch st1.data Sr y ∨ InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) y ∨
        (st1.data.dmem.get? y).isNone) := fun y h1 h2 h3 h4 h => by
    rcases h with h | h | h | h
    · exact h1 h
    · exact h2 (hstk y h)
    · exact h3 h
    · rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4
  have hkl : ∀ b ∈ σ.live, b ≠ (g (E.blkG t), 16 * (a.leaves t).ones.length) → b ∈ σ'.live :=
    fun b hb hne' => by rw [hlv']; exact (List.mem_erase_of_ne hne').mpr hb
  obtain ⟨lines, hpr, -⟩ := id hpool
  have hcell : ∀ j < T, ∀ o, 8 ≤ o → o < 24 → ¬(σ.own (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      scratch st1.data Sr (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      InRange (g (E.blkG t)) (16 * (a.leaves t).ones.length) (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) ∨
      (st1.data.dmem.get? (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o)).isNone) := fun j hj o _ ho hx => by
    have hf : PoolFoot T pool wp cell sc (scratchCell (sc.tbs j) sc.off + BitVec.ofNat 64 o) :=
      .inr (.inr (.inr (.inr ⟨j, hj, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩)))
    rcases hx with h | h | h | h
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inl h)
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inr (.inl h))
    · exact heap_not_pool hpre (hE _ h) hf
    · exact foot_not_pool hpre hSr hl hr hrt hpr hf (.inr (.inr h))
  have hres : ResAt m0 s (gC [] [] [] env st2.data) st1.data := by unfold ResAt; rw [hg2 150, hg2 151]; exact hp1.res
  refine ⟨hce, fresh2_none (by omega), (fun q hq => by rw [hBa] at hq; cases hq),
    (fun q hq => by rw [hBb] at hq; cases hq), hdf2, Base.next (fun j _ => hg2 j) hb1 hdf2,
    (show gC [] [] [] env st2.data taskG = _ by rw [hg2]; exact hp1.task), hp1.ones.keep fun j _ _ => hg2 j, hp1.run,
    hres.keep hso2 (fun i hi => ?_) (fun i hi => ?_),
    ((hp1.sep.keep (fun j _ => hg2 j) hso2 (fun i hi => ?_) hcell).mono (Nat.le_succ _)),
    σ', hrt2, fun b hb h1 h2 => hkl b (hlive b hb h1 h2) fun e => ?_,
    PoolNow.rtCall hpre hSr hl hr hrt hpool hpost (F := fun b => b ≠ (g (E.blkG t), 16 * (a.leaves t).ones.length))
      hkl (fun lines hpr j hj hpos' => ?_) (fun x h => heap_not_pool hpre (hE x h))
      (fun b _ ⟨q, hq, hm⟩ e => poolMem_not_rtMem hpre hm (hE q (by rw [e] at hq; exact hq))) hrt2, fun t' ht' => ?_,
    PsAt.rtCallF hpre hSr hl hr hps hrt hpost (F := fun b => b ≠ (g (E.blkG t), 16 * (a.leaves t).ones.length))
      hkl (fun pv w0 w8 b hb => hp1.sep.ps pv w0 w8 b hb t le_rfl hne)
      (fun x hx => ⟨fun h => psRc_not_heap hpre h (hE x hx), fun b hb hne' => live_not_in hla hb hlv hne' hx⟩), ?_⟩
  · -- the result
    obtain ⟨hnh, hns, hmap⟩ := res_not_heap hpre (σ0 := σ0) (T := T) (sc := sc) (a := a) (S := S) hi
    exact hW _ (fun ho => hnh (hrt.2.2 _ ho)) hns (fun h => hnh (hE _ h)) (hk0 _ hmap)
  · -- the point: its block live, apart from the clone's
    obtain ⟨hz, hlp, hh, hi'⟩ := hp1.res.pt hpt hi
    show ¬_
    rw [hg2 151]
    have hne' : (g 151, 24 * (g 150).toNat) ≠ (g (E.blkG t), 16 * (a.leaves t).ones.length) :=
      hp1.sep.pt hz t le_rfl hne
    exact hW _ (hla.1 _ hlp i hi') (hh.2.2 i hi').2.2
      (fun h => live_not_in hla hlp hlv hne' h (inRange_add_self hi')) (hh.1 i hi')
  · -- the proof's header
    have hx : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
    have hps' : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ ps_mem, hx⟩
    exact hW _ (psRc_not_own hpre hrt (.inl hx)) (regionsRc_not_stack hpre hps')
      (fun h => psRc_not_heap hpre (.inl hx) (hE _ h)) (hk0 _ (regionsRc_mapped hpre hps'))
  · -- an entry's live block is not the clone, handed out during the call
    have hpre0 := (pre_rt hpre).2.2.1
    have hb0 : b.2 = 16 * (a.leaves t).ones.length := by rw [e]
    rcases (hbn 0 hpos).1 with h | h
    · exact hpre0.1 b hb 0 (by omega) (by rw [e]; exact h)
    · have := (hpre0.2.2 b hb).1 0 (by omega)
      rw [e] at this
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- a worker's lines: not the clone (`Sep.line`)
    obtain ⟨⟨-, w8, w16, -⟩, -⟩ := hpr.1.2.2.2.1 j hj
    exact hp1.sep.line j hj _ _ w8 w16 hpos' t le_rfl hne
  · -- the clones after `t`: live, apart from `t`'s
    show E.CloneOk σ0 m0 σ' st2.data (gC [] [] [] env st2.data (E.blkG t')) (a.leaves t').ones
    rw [hg2]
    have hne't : ∀ hn' : (a.leaves t').ones ≠ [],
        (g (E.blkG t'), 16 * (a.leaves t').ones.length) ≠ (g (E.blkG t), 16 * (a.leaves t).ones.length) :=
      fun hn' e => absurd (hp1.sep.clone t' t (by omega) le_rfl hn' hne e) (fun h => by subst h; omega)
    have hc := hcl t' (by omega)
    refine hc.keepF hk2 hso2 (fun hn' hl' i hi => ?_) (fun hn' hl' => hkl _ hl' (hne't hn')) hrt2.2.1.1.1
    rcases hc with h0 | ⟨-, -, ⟨hmp', -, hbn'⟩, -⟩
    · exact absurd h0.1 hn'
    exact hW _ (hla.1 _ hl' i hi) (fun h => new_not_stack hpre (hbn' i hi).1 h)
      (fun h => live_not_in hla hl' hlv (hne't hn') h (inRange_add_self hi)) (hmp' i hi)
  · -- the point's block: live, handed out during the call
    show PtBlk S σ0 m0 T sc a (gC [] [] [] env st2.data 150) (gC [] [] [] env st2.data 151) σ' st2.data
    rw [hg2 150, hg2 151]
    refine hpt.imp_right fun ⟨hlp, hh⟩ => ⟨hkl _ hlp fun e => ?_, fun i hi => hk2 _ (hh.1 i hi), hh.2.1,
      fun i hi => ⟨(hh.2.2 i hi).1, hrt2.2.1.1.1 _ (hkl _ hlp fun e => ?_) i hi, (hh.2.2 i hi).2.2⟩⟩
    all_goals
      by_cases hz : g 150 = 0
      · rw [hz, show (0 : BitVec 64).toNat = 0 from rfl] at e
        have := congrArg Prod.snd e
        simp only at this
        omega
      · exact hp1.sep.pt hz t le_rfl hne e

/-- **A byte of the frame's first 48, the local area or its return slot** of a standard cut carrying
`Base` is in the entry's scratch stack, below RSP. -/
theorem lim_scratch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    {q : Nat × Nat × Nat} (hq : q = (0, 0, 48) ∨ q = (8, 0, 3072) ∨ q = (9, 0, 8)) {x : BitVec 64}
    (h : InLim (A.envAt k g d) [q] x) : scratch m0 S x := by
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  obtain ⟨hl64, hl1, hl2⟩ := hb.loc
  obtain ⟨q', hq', b, n, hrb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq'
  change (A.regions g)[q'.1]? = some (b, n) at hrb
  rw [scratch_iff hs]
  rcases hq with rfl | rfl | rfl
  · rw [(hAs.region g (by decide)).trans rfl] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hfx.base]; exact (BitVec.add_sub_cancel _ _).symm
    have h48 := rsp_sub_toNat hs (n := 48) (by omega)
    simp only at h1 h2
    rw [h17, h48] at h1 h2
    omega
  · rw [(hAs.region g (by decide)).trans rfl] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    simp only at h1 h2
    omega
  · rw [(hAs.region g (by decide)).trans rfl] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    simp only at h1 h2
    rw [hb.ret, toNat_sub_ofNat (by omega)] at h1 h2
    omega

/-- **What the outer memory is** at the return: memory code that dispatches may write (`DispatchMem`)
or an argument's. -/
theorem out_dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {x : BitVec 64} (h : Out σ0 S m0 T sc a x ∨ Unm m0 x) :
    DispatchMem S σ0 pool wp T sc m0 x ∨ InRegions (a.regions m0) x := by
  have hs := pre_stack hpre
  rcases h with (h | h | h | h | h) | h
  · exact .inl (.inr (.inl h))
  · rw [below_iff hs (by omega)] at h
    exact .inl (.inl ((scratch_iff hs).mpr ⟨h.1, by omega⟩))
  · exact .inr (freed_regions h)
  · obtain ⟨r, hr, hxr⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, List.mem_range.mp hi, .inr hxr⟩)))))
  · exact .inl (.inr (.inr (.inr (.inl (WakeW.poolMem hpre h)))))
  · exact .inl (.inr (.inr (.inl h)))

omit [Host] in
/-- **The runtime and the pool after the call** (`DispatchRt`, the blocks `freedB` freed), from the runtime
along the dispatches (`RtAtM`), the entry's live blocks it keeps, and the pool ready now (`PoolNow`). -/
theorem dispatchRt_of_now [Kraken.Labels] {σ : RtState} {d : MachineData}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem) :
    ∃ lines, DispatchRt rt σ0 σ pool wp cell T sc (freedB a) lines m0 d := by
  obtain ⟨lines, hpr, hli, ha, ht⟩ := hpool
  refine ⟨lines, ⟨hrt.1.1, hrt.2.1⟩, fun b hb h1 h2 => hlive b hb h2 h1, hpr,
    fun q hq => (ha.poolMem hq).imp_right And.right, fun i hi p hp => ?_, hrt.1.2, fun p hp => ?_, ht⟩
  · rcases hli i hi p hp with h | h | ⟨r, hr, h⟩ | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      exact .inl (.inr (.inr ⟨j, List.mem_range.mp hj, h⟩))
    · exact .inr h
  · rcases hrt.2.2 p hp with (h | h | ⟨j, hj, h⟩) | ⟨r, hr, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), h⟩)
    · exact .inr (.inr ⟨r, List.mem_append_left _ hr, h⟩)

/-- **`RET`'s return** (`f3`, all clones freed): `ProductsPost`, the result from `PRet`, the frees'
`FreesPost` from the runtime along the call (`RtAtM`), memory the frame's. -/
theorem ret_exit (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) RET.f3
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell sc a s sp bytes 3 g d) g st)
    (hm : Match (RET.f3.envAt k g st.data) RET.wkF3.S0 st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (RET.f3.envAt k g st.data))) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ ProductsPost rt S σ0 T pool wp cell sc a m0 st'.data := by
  have hb := hA.p.1
  have hAs : Std RET.f3 := cut2_std
  let env := RET.f3.envAt k g st.data
  obtain ⟨hpc', hrsp, hsv, hso⟩ := hA.exit hm hpc RET.exitF3
  have hso1 := hm.sameOutside_within hA.wf RET.freeLeaves.2.2.2.2.2.2.2.2.2.2.2.2
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env R.stk x → scratchRet m0 S x := fun x h =>
    E.stackLim_scratch hpre hS hAs hA.fixed hb (by decide) h
  have hb' : Base m0 g st'.data := ⟨hm.df.trans hb.df, hb.loc, hb.ret⟩
  have hp := hA.p.2.stack hpre hb' (fun _ _ => rfl) hso1 hk hR
  obtain ⟨σ, hrt, hlive, hpool, -, ⟨pv, hP, hprov, -⟩, hpt⟩ := hp.rt
  /- `IN_TASK`'s byte: `0`, as at the entry -/
  have htask : m0.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) = st'.data.dmem.get? (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
    have h0 := WordAt.get? (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 (i := 0) (by decide)
    have h24 : env.regions[24]? = some (g taskG, 1) := by
      show (RET.f3.regions g)[24]? = _
      unfold RET.f3; exact cut3_task g
    have hst := hA.m.known _ (show (⟨24, 0, 1, .lit 0⟩ : Write) ∈ RET.f3.words by decide) 0 (by decide)
    rw [Env.base_eq h24] at hst
    have hst' := hm.mem 24 (g taskG) 1 h24 0 (by decide)
    unfold memByte at hst'
    rw [RET.f3Task] at hst'
    rw [BitVec.add_zero] at h0
    rw [hp.task, BitVec.add_zero] at hst hst'
    rw [h0, hst']
    exact (hst.trans rfl).symm
  refine ⟨hpc', hrsp, σ, s.point, s.values, sp, bytes, g 151, (g 150).toNat, hp.run, hb'.df,
    ⟨dispatchRt_of_now hrt hlive hpool, hsv, hA.kept.trans hk, fun x hx => ?_⟩,
    ⟨pv, hP, hprov⟩, hp.res.1, hp.res.2, ?_⟩
  · -- memory: the frame's, `IN_TASK`'s byte restored
    by_cases ht : x = sc.tbs 0 + addrOf inTaskDtpoffLabel
    · subst ht; exact htask.symm
    refine hso x fun h => hx ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, hx'⟩ := h
      have hq' : q = (0, 0, 48) ∨ q = (24, 0, 1) ∨ q = (8, 0, 3072) ∨ q = (9, 0, 8) ∨ q = (0, 0, 48) := by
        simpa [RET.f3, cut3, cut2] using hq
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · exact .inl (.inl (lim_scratch hpre hS hAs hA.fixed hb (.inl rfl) ⟨_, List.mem_singleton_self _, hx'⟩))
      · exfalso
        obtain ⟨b, n, hrb, h1, h2⟩ := hx'
        change (RET.f3.regions g)[24]? = some (b, n) at hrb
        rw [show (RET.f3.regions g)[24]? = some (g taskG, 1) by unfold RET.f3; exact cut3_task g] at hrb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
        simp only at h1 h2
        exact ht (BitVec.eq_of_toNat_eq (by rw [← hp.task]; omega))
      · exact .inl (.inl (lim_scratch hpre hS hAs hA.fixed hb (.inr (.inl rfl)) ⟨_, List.mem_singleton_self _, hx'⟩))
      · exact .inl (.inl (lim_scratch hpre hS hAs hA.fixed hb (.inr (.inr rfl)) ⟨_, List.mem_singleton_self _, hx'⟩))
      · exact .inl (.inl (lim_scratch hpre hS hAs hA.fixed hb (.inl rfl) ⟨_, List.mem_singleton_self _, hx'⟩))
    · exact h
    · exact out_dispatch hpre hS (.inl h)
    · exact out_dispatch hpre hS (.inr h)
  · -- the point's block: the result's own
    rcases hpt with h0 | ⟨hl, hh⟩
    · exact .inl (by rw [h0]; rfl)
    · exact .inr ⟨_, le_rfl, hh, hl⟩

end

end

end ProverAsm.Bus.X64.Products.R
