module

public import ProverX64V3Clmul.Runtime.Witness.Joint.WriterCut
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Runtime.X64.AllocLone
import ProverAsm.Layout.X64.Build.D3.Job
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverAsm.Heavy

/-!
# A claim of the committed writer's job in a process with a pool of two threads (x86-64)

**`okC`** and **`loneC`**: the state `mC` at the entry of `run`'s trampoline meets `Run.Ok` and `LonePre`, on each host with the facts of `HostFacts` and `ThreadFacts`.

- The memory is the one of the cut (`CutMem.lean`) with the job's environment at `0x400000`. So `TOPOLOGY` has two threads, the pool is set up (`readyC`), and the padding lanes are `build`'s.
- The claim has two tasks: the first writes one input, a zero state at `0x500000`, the second copies the padding lanes. The column has `2 ^ 10` rows, at `0x600000`.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverAsm.Witness.WriterClaim

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime hiding Ctx
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out mapped_of w z noWrap_of)
open ProverAsm.Witness.LayoutBuild (rsp length_ws usz_ws wordAt_ws wordOf_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL dL bufs own_sub HeapOk heapL dL_some dL_get)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.WriterStart
open ProverAsm.Model.Witness.Columns
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S3
open ProverAsm.Witness.WriterCut
open ProverAsm.Witness.X64.Tramp.Run (Ctx rdTables)
open ProverAsm.Witness.X64.Lanes (InTables TablesIn tableAddr)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The claim -/

/-- The environment's words, from `0x400000`: its one word, the closure's seven, `written`, `depth`, `slots`' (no extent), the column's three, the padding's two. -/
def envWs : List Nat := [0x400008, 0x400040, 0x500000, 1, 0x400048, 0x400050, 0x400058, 0x400070, 1, 12, 2 ^ 64 - 1, 0x600000, 1024, 50, adr 68, 25600]

variable [Host] [End] (G C : Label → Nat) (k : Nat)

/-- The data memory. -/
@[irreducible] noncomputable def dC : DataMem := storeAll (dU G C k hU) [(0x400000#64, 128, envWs.flatMap w)]

/-- The machine at the trampoline's entry. -/
noncomputable def mC : MachineData := { regs := { rsp := 0x700008, rdi := 0x400000, rsi := 0, rdx := 2 }, dmem := dC G C k, fsBase := ProverAsm.Runtime.LibcWitness.modelTp }

/-- The bytes that the claim reads. -/
def readC (q : BitVec 64) : Prop :=
  InRange 0x400000#64 128 q ∨ InRange 0x500000#64 200 q ∨ InRange (BitVec.ofNat 64 (adr 68)) 204800 q ∨ InTables rdTables q

/-- The claim. -/
noncomputable def ctxC : Ctx where
  m0 := mC G C k
  rt := wrt 64
  S := 42384
  S' := 40984
  R := readC
  W := InRange 0x600000#64 409600
  start := 0
  stop := 2
  data := 0x400000
  c := 0x400008
  w := 0x400040
  dp := 0x400048
  sl := 0x400050
  cp := 0x400058
  pd := 0x400070
  inp := 0x500000
  col := 0x600000
  pad := BitVec.ofNat 64 (adr 68)
  written := 1
  depth := 12
  nInputs := 1
  n := 1024
  slots := 50
  padLen := 25600
  nBlocks := 2
  shape := ⟨10, 12⟩

section
variable {G C : Label → Nat} {k : Nat} {q : BitVec 64}

theorem envHold : HoldsAt (dC G C k) 0x400000#64 (envWs.flatMap w) := by
  unfold dC
  exact holdsAt_storeAll [(0x400000#64, 128, envWs.flatMap w)] _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, length_ws]; decide)
    (by constructor <;> simp) _ List.mem_cons_self

theorem outC (h : ¬ (0x400000 ≤ q.toNat ∧ q.toNat < 0x400080)) : (dC G C k).get? q = (dU G C k hU).get? q := by
  unfold dC
  refine get?_storeAll_out q _ _ fun e he i hi hq ↦ h ?_
  obtain rfl := List.mem_singleton.1 he
  have hi : i < 128 := by simpa only [length_ws, show envWs.length = 16 from rfl] using hi
  rw [← hq]
  show 0x400000 ≤ (0x400000#64 + BitVec.ofNat 64 i).toNat ∧ (0x400000#64 + BitVec.ofNat 64 i).toNat < 0x400080
  rw [show 0x400000#64 = BitVec.ofNat 64 0x400000 from rfl, nat_add (by omega)]
  omega

theorem keptC : Kept (dU G C k hU) (dC G C k) := fun q hq ↦ by
  by_cases h : 0x400000 ≤ q.toNat ∧ q.toNat < 0x400080
  · have := envHold (G := G) (C := C) (k := k) (q.toNat - 0x400000) (by rw [length_ws, show envWs.length = 16 from rfl]; omega)
    rw [show 0x400000#64 + BitVec.ofNat 64 (q.toNat - 0x400000) = q from BitVec.eq_of_toNat_eq (by
      rw [show 0x400000#64 = BitVec.ofNat 64 0x400000 from rfl, nat_add (by omega)]; omega)] at this
    rw [this]; rfl
  · rw [outC h]; exact hq

theorem someC (h : q.toNat < 0x40001000) : ((dC G C k).get? q).isSome := keptC q (someU h)

theorem mapC {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dC G C k) (BitVec.ofNat 64 A) n := fun i hi ↦ someC (by rw [nat_add (by omega)]; omega)

omit [Host] [End] in
theorem ownC (h : σU.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := ownK (ownU h)

theorem rtC (hF : HostFacts G C) {B : Nat} : RtAt (wrt B) σU (dC G C k) := by
  refine RtAt.of_keep (rtU hF) keptC (fun p hp ↦ outC (by have := ownC hp; omega)) fun l hl i hi ↦ outC ?_
  obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

/-- **The pool of two threads is ready there too.** -/
theorem readyC (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σU 2 pE wE cellW (scW C) (dC G C k) := by
  have arr : ∀ q, InRange wE (workerBytes * 2) q → (dU G C k hU).get? q = (dK G C).get? q := arrU
  refine PoolReady.of_agree (readyU (k := k) hF hT) ⟨rfl, rfl⟩ (rtC (B := 0) hF).2.1 (fun q _ hm ↦ keptC q hm) (fun q hq _ ↦ outC ?_) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ .inl h)
    fun q ⟨i, _, hi, hx⟩ ↦ outC (by have := word_at hT hi (.inl hx); omega)
  rcases hq with hq | ⟨i, hi, h⟩
  · have hq : DispatchReads pE wE 2 cellW (dK G C) q := hq.imp (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun _ ↦ arr) q).mp id
    have := work_low hF hT (reads_back hF (.inl hq))
    omega
  · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
    omega

theorem stackC (h : scratchRet (mC G C k) 42384 q) : 0x6F5A78 ≤ q.toNat ∧ q.toNat < 0x700010 := by
  have h : InRange (0x700008#64 - BitVec.ofNat 64 42384) (42384 + 8) q := h
  rw [show 0x700008#64 - BitVec.ofNat 64 42384 = BitVec.ofNat 64 0x6F5A78 by decide] at h
  exact rgN h (by decide)

/-- The constants are in the image. -/
theorem tablesC (hF : HostFacts G C) (hT : ThreadFacts C) : TablesIn (dC G C k) rdTables ∧ ∀ q, InTables rdTables q → (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ GotApart q 1 := by
  have hm : ∀ t ∈ rdTables, (t.1, t.2.1) ∈ proveImageAll.tables := by decide +kernel
  have at_ : ∀ q, InTables rdTables q → (q.toNat < 4744 ∨ 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∧ GotApart q 1 := fun q ⟨t, ht, hq⟩ ↦
    fixed_where hF ⟨_, table_fixed (hm t ht), hq⟩
  have h := (ProverAsm.Layout.X64.Build.D3.tables_at (preU hF hT) (Nat.le_refl _) (pastU (k := k) (B := 64) (S := 8) (it := tbP + addrOf inTaskDtpoffLabel) hF hT)).1
  refine ⟨fun t ht ↦ ⟨fun i hi ↦ ?_, (h t ht).2⟩, at_⟩
  rw [outC (by have := (at_ _ ⟨t, ht, ProverAsm.Runtime.inRange_add hi⟩).1; omega)]
  exact (h t ht).1 i hi

omit [End] in
theorem gotC (hF : HostFacts G C) (h : 4744 ≤ q.toNat) : GotApart q 1 := WarmProve.got_byte hF h

omit [Host] [End] in
theorem padC : 0x10100750 ≤ adr 68 ∧ adr 68 + 204800 ≤ 0x1fffffe0 := by decide +kernel

theorem readAt (hF : HostFacts G C) (hT : ThreadFacts C) (h : readC q) : ¬ (0x600000 ≤ q.toNat ∧ q.toNat < 0x700010) ∧ q.toNat < 0x40001000 ∧ ¬ σU.own q ∧ GotApart q 1 := by
  have hp := padC
  rcases h with h | h | h | h
  · have := rgN (A := 0x400000) h (by decide)
    exact ⟨by omega, by omega, fun ho ↦ by have := ownC ho; omega, gotC hF (by omega)⟩
  · have := rgN (A := 0x500000) h (by decide)
    exact ⟨by omega, by omega, fun ho ↦ by have := ownC ho; omega, gotC hF (by omega)⟩
  · have hq := rgN h (by omega)
    refine ⟨by omega, by omega, ?_, gotC hF (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Layout.X64.Build.inRange_eq h
    exact (heapU (k := 0) hF).2.1.1 _ (padU (k := 0) hF hT).live i (by exact hi)
  · obtain ⟨h1, h2⟩ := (tablesC (k := 0) hF hT).2 q h
    exact ⟨by omega, by omega, fun ho ↦ by have := ownC ho; omega, h2⟩

theorem rtPreC (hF : HostFacts G C) : RtPre (wrt 64) 42384 σU (mC G C k) := by
  obtain ⟨h1, h2, h3⟩ := rtC (k := k) (B := 64) hF
  refine ⟨⟨(by decide : 42384 ≤ 0x700008), (by decide : 0x700008 + 8 ≤ 2 ^ 64), fun i hi ↦ someC ?_⟩, h1, h2, fun q hq ho ↦ ?_, h3, fun l hl i hi hs ↦ ?_⟩
  · have := stackC (G := G) (C := C) (k := k) (ProverAsm.Runtime.inRange_add hi)
    omega
  · have := stackC hq
    have := ownC ho
    omega
  · have := stackC hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

/-- **The claim is alone on its thread.** -/
theorem loneC (hF : HostFacts G C) (hT : ThreadFacts C) : LonePre (wrt 64) 42384 σU (ctxC G C k).R (ctxC G C k).W [] σU.live (ctxC G C k).m0 where
  rt := rtPreC hF
  live := List.Perm.refl _
  off := fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  use p hp := by
    have h : p.toNat < 0x40001000 ∧ ¬ σU.own p := by
      rcases hp with hp | hp
      · have := readAt hF hT hp
        exact ⟨this.2.1, this.2.2.1⟩
      · have := rgN (A := 0x600000) hp (by decide)
        exact ⟨by omega, fun ho ↦ by have := ownC ho; omega⟩
    have hs : ((ctxC G C k).m0.dmem.get? p).isSome := someC h.1
    refine ⟨hs, fun hz ↦ hz.elim h.2 fun hz ↦ hz.elim (fun hn ↦ ?_) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩
    rw [Option.isNone_iff_eq_none.1 hn] at hs
    cases hs
  got l hl i hi hw := by
    have := rgN (A := 0x600000) hw (by decide)
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega
  hole q hq := by
    unfold InHole at hq
    show ((dC G C k).get? q).isNone
    rw [outC (by omega), placeU (by omega)]
    exact holeK q hq

/-- The environment's words. -/
theorem wordsC : ∀ x ∈ (ctxC G C k).ws, WordAt (dC G C k) x.1 8 x.2 ∧ x.1.toNat % 8 = 0 ∧ 0x400000 ≤ x.1.toNat ∧ x.1.toNat + 8 ≤ 0x400080 := by
  have h : ∀ x ∈ (ctxC G C k).ws, ∃ i < 16, x = (0x400000#64 + BitVec.ofNat 64 (8 * i), envWs.getD i 0) := by
    have : (ctxC G C k).ws = [(0x400000, 0x400008), (0x400008, 0x400040), (0x400040, 1), (0x400010, 0x500000), (0x400018, 1), (0x400020, 0x400048), (0x400048, 12), (0x400028, 0x400050), (0x400030, 0x400058),
        (0x400058, 0x600000), (0x400060, 1024), (0x400068, 50), (0x400038, 0x400070), (0x400070, adr 68), (0x400078, 25600), (0x400050, 2 ^ 64 - 1)] := by
      show _ = _
      simp only [Ctx.ws, ctxC, runWords, slotsWords]
      rfl
    rw [this]
    decide +kernel
  intro x hx
  obtain ⟨i, hi, rfl⟩ := h x hx
  have hv : ∀ i < 16, envWs.getD i 0 < 2 ^ 64 := by decide +kernel
  have hl : envWs.length = 16 := rfl
  have ht : (0x400000#64 + BitVec.ofNat 64 (8 * i)).toNat = 0x400000 + 8 * i := nat_add (A := 0x400000) (by omega)
  refine ⟨wordAt_ws envHold i _ (by rw [hl]; exact hi) rfl (by rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]) (hv i hi), ?_, ?_, ?_⟩ <;> (dsimp only; rw [ht]; omega)

theorem notOth (h : readC q) : ¬ (ctxC G C k).Oth q := fun hn ↦ hn (.inl h)

/-- **The premises of the claim hold.** -/
theorem okC (hF : HostFacts G C) (hT : ThreadFacts C) : ProverAsm.Witness.X64.Tramp.Run.Ok (ctxC G C k) := by
  have env : ∀ x ∈ (ctxC G C k).ws, ∀ i < 8, 0x400000 ≤ (x.1 + BitVec.ofNat 64 i).toNat ∧ (x.1 + BitVec.ofNat 64 i).toNat < 0x400080 := fun x hx i hi ↦ by
    obtain ⟨-, -, h1, h2⟩ := wordsC x hx
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcol : ∀ {p}, InRange (ctxC G C k).col (8 * ((ctxC G C k).slots * (ctxC G C k).n)) p → 0x600000 ≤ p.toNat ∧ p.toNat < 0x664000 := fun {p} h ↦ by
    have h : InRange 0x600000#64 (8 * (50 * 1024)) p := h
    rw [show 8 * (50 * 1024) = 409600 by decide] at h
    exact rgN (A := 0x600000) h (by decide)
  have hin : ∀ {p}, readC p → ¬ scratchRet (ctxC G C k).m0 (ctxC G C k).S p ∧ (ctxC G C k).Off p ∧ ¬ InRange (ctxC G C k).col (8 * ((ctxC G C k).slots * (ctxC G C k).n)) p := fun {p} h ↦ by
    have hr := readAt hF hT h
    refine ⟨fun hs ↦ ?_, ⟨notOth h, hr.2.2.2⟩, fun hc ↦ ?_⟩
    · have := stackC hs
      omega
    · have := hcol hc
      omega
  have hpd := padC
  exact
    { rdi := rfl, rsi := rfl, rdx := rfl, claim := (by decide : 0 < 2), stack := (rtPreC hF).1, align := (by decide : (0x700008#64).toNat % 16 = 8), big := (by decide : 40984 + 1400 ≤ 42384), budget := (by decide : 64 + 1328 ≤ 40984)
      words := fun x hx ↦ (wordsC x hx).1
      noWrap := fun x hx ↦ by have := (wordsC x hx).2.2.2; unfold NoWrap; omega
      wordsOff := fun x hx i hi hs ↦ by have := env x hx i hi; have := stackC hs; omega
      closure := (by decide : (0x400008#64).toNat + 56 ≤ 2 ^ 64)
      got := ⟨fun l hl ↦ by have := (rtPreC (k := k) hF).2.2.2.2.1.1 l hl; exact ⟨this.1, this.2.1⟩, fun q hq ↦ gotC hF (by have := stackC hq; omega)⟩
      offWords := fun x hx i hi ↦ by
        have := env x hx i hi
        exact (hin (.inl (rgN' (A := 0x400000) (by omega) (by decide)))).2.1
      df := rfl, hn := rfl, stopLe := Nat.le_refl _, colNoWrap := (by decide : (0x600000#64).toNat + 8 * (50 * 1024) ≤ 2 ^ 64)
      wordsCol := fun x hx i hi hc ↦ by have := env x hx i hi; have := hcol hc; omega
      colOff := fun p hp ↦ by have := hcol hp; exact ⟨fun hs ↦ by have := stackC hs; omega, gotC hF (by omega)⟩
      mineW := fun p ⟨t, _, ht, s, hs, hp⟩ ↦ by
        have ht : t < 2 := ht
        have hs : s < 50 := hs
        have hp : InRange (BitVec.ofNat 64 0x600000 + BitVec.ofNat 64 (8 * (s * 1024 + 512 * t))) 4096 p := hp
        rw [← BitVec.ofNat_add] at hp
        have := rgN hp (by omega)
        exact rgN' (A := 0x600000) (n := 409600) (by omega) (by decide)
      colMapped := by
        show Mapped (dC G C k) (BitVec.ofNat 64 0x600000) (8 * (50 * 1024))
        exact mapC (by decide)
      slotsPos := (by decide : 0 < 50)
      padOk := fun _ ↦
        { padNe := (by decide +kernel : BitVec.ofNat 64 (adr 68) ≠ 0), padLen_eq := rfl
          padNoWrap := by show (BitVec.ofNat 64 (adr 68)).toNat + 204800 ≤ 2 ^ 64; rw [nat_ofNat (by omega)]; omega
          padMapped := mapC (A := adr 68) (n := 204800) (by omega)
          colPad := by
            show (0x600000#64).toNat + 8 * (50 * 1024) ≤ (BitVec.ofNat 64 (adr 68)).toNat ∨ _
            have e : (BitVec.ofNat 64 (adr 68)).toNat = adr 68 := nat_ofNat (by omega)
            exact .inl (by rw [e]; have : (0x600000#64).toNat = 0x600000 := rfl; omega)
          padOff := fun p hp ↦ ⟨(hin (.inr (.inr (.inl hp)))).1, (hin (.inr (.inr (.inl hp)))).2.1⟩
          padVal := fun s hs i hi ↦ by
            have hs : s < 50 := hs
            have h : WordAt (dU G C k hU) (BitVec.ofNat 64 (adr 68) + BitVec.ofNat 64 (8 * (512 * s + i))) 8 (lane (512 * s + i)) := (padU (k := k) hF hT).words (512 * s + i) (by show _ < 25600; omega)
            have h : WordAt (dC G C k) (BitVec.ofNat 64 (adr 68) + BitVec.ofNat 64 (8 * (512 * s + i))) 8 (lane (512 * s + i)) := h.of_agree fun j hj ↦ outC (by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, nat_add (by omega)]
              omega)
            rw [Nat.mul_comm s 512]
            rw [show (ctxC G C k).shape.depth = 12 from rfl, show (ctxC G C k).m0.dmem = dC G C k from rfl, show (ctxC G C k).pad = BitVec.ofNat 64 (adr 68) from rfl]
            exact h }
      inpNoWrap := (by decide : (0x500000#64).toNat + 200 * 1 ≤ 2 ^ 64)
      inpMapped := mapC (A := 0x500000) (n := 200) (by decide)
      inpOff := fun p hp ↦ hin (.inr (.inl hp))
      tables := (tablesC hF hT).1
      tabOff := fun p hp ↦ hin (.inr (.inr (.inr hp)))
      linStack := (by decide : ProverAsm.Statement.Keccak.linearStack ≤ 40984), pdNoWrap := (by decide : (0x400070#64).toNat + 16 ≤ 2 ^ 64), cpNoWrap := (by decide : (0x400058#64).toNat + 24 ≤ 2 ^ 64)
      valid := ⟨(by decide : 9 ≤ 10), (by decide : 0 < 12), (by decide : 12 ∣ 24)⟩, slots_eq := (by decide : 50 = (⟨10, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).slots), depth_eq := rfl, n_eq := (by decide : 1024 = (⟨10, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).n), nBlocks_eq := (by decide : 2 = (⟨10, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape).nBlocks), written_eq := (by decide : 1 = (1 + 511) / 512) }

end

end

#guard_axioms okC
#guard_axioms loneC
#guard_axioms readyC

end ProverAsm.Witness.WriterClaim
