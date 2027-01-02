import ProverX64V3Clmul.Runtime.Witness.Joint.MlePre
import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
import ProverAsm.Heavy

/-!
# States with two threads that hold any heap blocks and any words

`Good σ d h`: the runtime of the model library is at `σ` in the memory `d` with the heap's bump value `h`, and the process is the one of `TwoState.lean`: `TOPOLOGY` counts two threads, `POOL` is set up
with its second worker, the image is loaded. It has what a call that dispatches asks for (`DispAt`, `Disp.There`).

- `good_start`: such a state.
- `good_data`: the state of `TwoState.lean` with any data is good.
- `Good.step`: from a good state, the library hands out blocks of any sizes, and the program writes any words into these blocks and into the free bytes from `0x20000000` to `0x28000000` (`Area`). The
  result is good, the blocks are live, and the words are there.
- `Good.tcall`, `Good.imageOff`: the common premises of `prove_layer` and `open` at a good state, for a stack in `Area`.

The memory is a function and is not evaluated. The states are built: no run is shown to reach them. The library is the model library, which is code on the host; nothing here uses where this code is.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN' HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Statement.Commit.X64 (PoolReady)
open ProverX64V3Clmul.Mle.FillTab (DispAt mleDisp vtSlot vtLabel)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts Put putAll putAll_kept putAll_out putAll_in le_nexts)

/-- The dispatch of the pool of two threads. -/
abbrev XG (C : Label → Nat) [Kraken.Labels] : ProverX64V3Clmul.Mle.FillTab.Disp := mleDisp 2 pE wE cellW (scW C) sT.thr

/-- Labels of the image, besides the statics, of bytes that a dispatch or a worker's start reads. -/
def sharedLabels : List Label := [inTaskTlsIndexLabel, vtLabel, fillConst] ++ roLabels

/-- **Where a byte is that a dispatch shares with the workers.** -/
def Where [Kraken.Labels] (q : BitVec 64) : Prop := Busy q ∨ q = itT ∨ q.toNat < 4744 ∨ ∃ l ∈ sharedLabels, Win l q

theorem shared_in : inTaskTlsIndexLabel ∈ proveLabels ∧ vtLabel ∈ proveLabels ∧ fillConst ∈ proveLabels := by decide +kernel

/-- **A good state.** -/
structure Good [Kraken.Labels] (C : Label → Nat) (σ : RtState) (d : DataMem) (h : Nat) : Prop where
  inv : HeapInv σ d h
  apart : LiveApart σ d
  got : GotSlots σ d
  disp : DispAt (XG C) σ (scW C).lines d
  there : (XG C).There σ (scW C).lines d
  file : FileAt proveImageAll d
  some' : ∀ q : BitVec 64, q.toNat < 0x40001000 → (d.get? q).isSome
  none' : ∀ q : BitVec 64, 0x40001000 ≤ q.toNat → d.get? q = none
  own : ∀ q, σ.own q → sT.own q
  shared : ∀ q, (XG C).Shared (scW C).lines d q → Where q
  writes : ∀ q, (XG C).W (scW C).lines d q → ∀ r ∈ proveImageAll.fixed, ¬ InRange r.1 r.2 q

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {h : Nat} {q : BitVec 64}

theorem where_area (hF : HostFacts G C) (hT : ThreadFacts C) (hq : Where q) : ¬ Area q := by
  rcases hq with hq | rfl | hq | ⟨l, -, hq⟩
  · exact busy_area (fun _ h ↦ (win_low hF h).2) hq
  · have := it_at hT
    unfold Area
    omega
  · unfold Area
    omega
  · have := win_low hF hq
    unfold Area
    omega

/-- A byte of the image under another label. -/
theorem where_win (hF : HostFacts G C) (hT : ThreadFacts C) {l : Label} (h1 : ∀ s ∈ busyStatics, s.1 ≠ l) (h2 : l ∉ sharedLabels) (hw : Win l q) : ¬ Where q := by
  have hl := win_low hF hw
  rintro (hq | rfl | hq | ⟨l', hl', hq⟩)
  · exact busy_win h1 hw hl.2 hq
  · have := it_at hT
    omega
  · omega
  · exact h2 (win_one hq hw ▸ hl')

section
variable [End]

theorem shared_where (hF : HostFacts G C) (hT : ThreadFacts C) {es : List Commit.Ent} (hD : Data es) (hq : (XG C).Shared (scW C).lines (dT G C es) q) : Where q := by
  have hit : (XG C).it = itT := ProverX64V3Clmul.Mle.FillTab.mleDisp_it ..
  have late : (XG C).Late q → Busy q := fun h ↦ late_busy hF hT h
  have rd : DispatchReads pE wE 2 cellW (dT G C es) q → Busy q := reads_busy hF hT hD
  have pub : ProverX64V3Clmul.Runtime.PubBytes (XG C).it (XG C).cell q → Where q := by
    rintro ((h | h | h) | h | h)
    · exact .inl (rd (.inr (.inl h)))
    · exact .inl (rd (.inr (.inr (.inl h))))
    · exact .inl (rd (.inr (.inr (.inr (.inr h)))))
    · exact .inr (.inl ((byte_one h).trans hit))
    · exact .inl (rd (.inr (.inr (.inr (.inl h)))))
  rcases hq with (⟨-, h | h⟩ | h | ⟨i, -, h⟩) | h | h | ⟨i, hi, h⟩ | h | h | h | ⟨-, h⟩
  · exact .inl (rd (.inl h))
  · exact .inl (late h)
  · exact .inr (.inl ((byte_one h).trans hit))
  · exact absurd h (no_line (i := i))
  · exact pub h
  · exact .inr (.inr (.inr ⟨_, List.mem_cons_self, win_of0 hF shared_in.1 (by decide) h⟩))
  · exact .inl (scratch_busy hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩)
  · exact .inr (.inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, win_of hF shared_in.2.1 (o := vtableCall) (by decide) h⟩))
  · exact .inr (.inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), win_of0 hF shared_in.2.2 (by decide) h⟩))
  · exact .inl (worker_busy hF hT hD h)
  · rcases ro_at hF h with h | ⟨l, hl, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨l, List.mem_append_right _ hl, h⟩))

/-- **A good state**, with no block but those of the pool and one of 64 bytes. -/
theorem good_start (hF : HostFacts G C) (hT : ThreadFacts C) : Good C sT (dT G C esM) 0x10000510 := by
  have hp := (mleEvalPar_pre_two (S := 65536) hF hT (Nat.le_refl _)).parts
  have hD := data_mle
  obtain ⟨-, ha, hg⟩ := rtAt hF hD
  refine ⟨(alloc_ok hF).2.frame fun p hp ↦ dT_heap hD fun h ↦ ?_, ha, hg, hp.dispAt, hp.there (Nat.le_refl 2), file_at hF hD, fun _ h ↦ dT_some hD h, fun _ h ↦ dT_none hD h, fun _ h ↦ h,
    fun _ h ↦ shared_where hF hT hD h, fun q hq r hr hin ↦ ?_⟩
  · have := own_at hp
    unfold Area at h
    omega
  · have hlow := (fixed_off hF hr hin).1
    have stat : ∀ s ∈ proveImageAll.statics, ¬ InRange (addrOf s.1) s.2 q := fun s hs hx ↦
      (link_ok hF).off r hr (addrOf s.1, s.2) (List.mem_map.2 ⟨s, List.mem_append_left _ hs, rfl⟩) q hin hx
    have hit : (XG C).it = itT := ProverX64V3Clmul.Mle.FillTab.mleDisp_it ..
    rcases hq with ⟨-, h | h⟩ | h | ⟨i, -, h⟩
    · have := pool_at hD h
      omega
    · rcases late_at hT (show LateMem LibcWitness.Two.σ2 2 tbE q from h) with h | ⟨l, hl, h⟩
      · omega
      · exact stat l (start_statics l hl) h
    · have := it_at hT
      rw [(byte_one h).trans hit] at hlow
      omega
    · exact no_line (i := i) h

end

/-- A region that the program may write after the blocks `bl` are handed out: free bytes of `Area`, or bytes of a block. -/
def Room (bl : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop :=
  (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ bl, b.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2

/-- **A region for a call's data**: no byte is the runtime's or shared by a dispatch, all are in the heap or in `Area`. -/
def Calm' (C : Label → Nat) (σ : RtState) (d : DataMem) (r : BitVec 64 × Nat) : Prop :=
  r.1.toNat + r.2 ≤ 0x28000000 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ¬ (XG C).Shared (scW C).lines d q ∧ 0x10000000 ≤ q.toNat ∧ q.toNat < 0x28000000

omit [Kraken.Labels] in
theorem in_nat {r : BitVec 64 × Nat} (h : InRange r.1 r.2 q) (hr : r.1.toNat + r.2 ≤ 0x28000000) : r.1.toNat ≤ q.toNat ∧ q.toNat < r.1.toNat + r.2 :=
  (NativeRustcX64.Sym.inRange_iff (by omega)).mp h

theorem calm_mem (hF : HostFacts G C) (hT : ThreadFacts C) (g : Good C σ d h) {r : BitVec 64 × Nat} (hr : 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) : Calm' C σ d r :=
  ⟨hr.2, fun q hq ↦ by
    have hq := in_nat hq hr.2
    have ha : Area q := ⟨by omega, by omega⟩
    exact ⟨fun ho ↦ by have := own_at (g.own q ho); omega, fun hs ↦ where_area hF hT (g.shared q hs) ha, by omega, by omega⟩⟩

theorem Calm'.sub {r r' : BitVec 64 × Nat} (hc : Calm' C σ d r) (h1 : r.1.toNat ≤ r'.1.toNat) (h2 : r'.1.toNat + r'.2 ≤ r.1.toNat + r.2) : Calm' C σ d r' :=
  have h0 := hc.1
  ⟨by omega, fun q hq ↦ hc.2 q (by
    have := in_nat hq (by omega)
    exact (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega))⟩

/-- **The result of a step** from `σ`, `d`: the blocks `bl`, the words `es`. -/
structure Stepped (C : Label → Nat) (σ σ' : RtState) (d d' : DataMem) (h : Nat) (bl : List (BitVec 64 × Nat)) (es : List Put) : Prop where
  good : Good C σ' d' h
  live : ∀ b, b ∈ σ'.live ↔ b ∈ bl ∨ b ∈ σ.live
  own : ∀ p, σ'.own p → σ.own p
  from' : ∀ b ∈ bl, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i)
  calm : ∀ b ∈ bl, Calm' C σ' d' b
  words : ∀ e ∈ es, ∀ i < e.2.1, d'.get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)
  same : ∀ q, ¬ σ.own q → (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → d'.get? q = d.get? q
  same' : ∀ q, ¬ σ.own q → ¬ Area q → d'.get? q = d.get? q
  shared : ∀ q, (XG C).Shared (scW C).lines d' q ↔ (XG C).Shared (scW C).lines d q
  threads : SameThreads σ σ'

/-- **The step**: blocks of the sizes `ns`, and words in them and in `Area`. -/
theorem Good.step (hF : HostFacts G C) (hT : ThreadFacts C) (g : Good C σ d h) (ns : List Nat) (es : List Put) (h0 : ∀ n ∈ ns, 0 < n) (hn : nexts h ns ≤ 0x1fffff00)
    (hr : ∀ e ∈ es, Room (blocksAt h ns) (e.1, e.2.1)) (hp : es.Pairwise fun a b ↦ Apart a.1 a.2.1 b.1 b.2.1) :
    ∃ σ' d', Stepped C σ σ' d d' (nexts h ns) (blocksAt h ns) es := by
  obtain ⟨σ', d1, H⟩ := granted ns σ d h g.inv g.apart g.got h0 hn
  have ownR : ∀ {q}, σ.own q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun ho ↦ (own_at (g.own _ ho)).1
  -- A block's place.
  have bl_at : ∀ b ∈ blocksAt h ns, 0x10000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x20000000 := fun b hb ↦ by
    have hl := (H.live b).2 (.inl hb)
    obtain ⟨-, hw, -, -, hb0, -⟩ := H.apart.2.2 b hl
    have h1 := ownR (H.from' b hb 0 hb0)
    have h2 := ownR (H.from' b hb (b.2 - 1) (by omega))
    have := b.1.isLt
    unfold NoWrap at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2
    omega
  have bl_own : ∀ b ∈ blocksAt h ns, ∀ {q}, InRange b.1 b.2 q → σ.own q ∧ ¬ σ'.own q := fun b hb {q} hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ⟨H.from' b hb i hi, H.apart.1 b ((H.live b).2 (.inl hb)) i hi⟩
  have room_top : ∀ e ∈ es, e.1.toNat + e.2.1 ≤ 0x28000000 := fun e he ↦ by
    rcases hr e he with h | ⟨b, hb, h1, h2⟩
    · exact h.2
    · have := bl_at b hb
      dsimp only at h2
      omega
  -- A written byte is in `Area` or in a block.
  have room_at : ∀ e ∈ es, ∀ {q}, InRange e.1 e.2.1 q → Area q ∨ ∃ b ∈ blocksAt h ns, InRange b.1 b.2 q := fun e he {q} hq ↦ by
    have hq := in_nat (r := (e.1, e.2.1)) hq (room_top e he)
    dsimp only at hq
    rcases hr e he with h | ⟨b, hb, h1, h2⟩
    · dsimp only at h
      exact .inl ⟨by omega, by omega⟩
    · have := bl_at b hb
      dsimp only at h1 h2
      exact .inr ⟨b, hb, (NativeRustcX64.Sym.inRange_iff (by omega)).mpr (by omega)⟩
  have hw : ∀ e ∈ es, NoWrap e.1 e.2.1 := fun e he ↦ by
    have := room_top e he
    unfold NoWrap
    omega
  have out : ∀ q, (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → (putAll d1 es).get? q = d1.get? q := fun q hq ↦ putAll_out es d1 fun e he ↦ ⟨by have := room_top e he; omega, hq e he⟩
  have same : ∀ q, ¬ σ.own q → (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → (putAll d1 es).get? q = d.get? q := fun q h1 h2 ↦ (out q h2).trans (H.same q h1)
  have same' : ∀ q, ¬ σ.own q → ¬ Area q → (putAll d1 es).get? q = d.get? q := fun q h1 h2 ↦ same q h1 fun e he hq ↦
    (room_at e he hq).elim h2 fun ⟨b, hb, hq⟩ ↦ h1 (bl_own b hb hq).1
  have kept : Kept d (putAll d1 es) := fun p hp ↦ putAll_kept es d1 p (H.kept p hp)
  have shd : ∀ q, (XG C).Shared (scW C).lines d q → ¬ σ.own q ∧ (putAll d1 es).get? q = d.get? q := fun q hq ↦
    have h1 := (g.disp.own q hq).1
    ⟨h1, same' q h1 (where_area hF hT (g.shared q hq))⟩
  have harr : 2 ≤ (XG C).T → ∀ q, InRange (XG C).wp (workerBytes * (XG C).T) q → (putAll d1 es).get? q = d.get? q :=
    fun hT q hq ↦ (shd q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_array hT hq)).2
  have iff := ProverX64V3Clmul.Mle.FillTab.Disp.shared_congr (X := XG C) (lines := (scW C).lines) harr
  have hla : LiveApart σ' (putAll d1 es) := ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ putAll_kept es d1 _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩
  have hlow : ∀ q : BitVec 64, q.toNat < 0x5000000 → (putAll d1 es).get? q = d.get? q := fun q hq ↦ same' q (fun ho ↦ by have := ownR ho; omega) fun ha ↦ by unfold Area at ha; omega
  have hgot : GotSlots σ' (putAll d1 es) := ⟨fun l hl ↦ ⟨(g.got.1 l hl).1.of_agree fun i hi ↦ hlow _ (by
      obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e, nat_add (by omega)]
      omega), (g.got.1 l hl).2.1, fun i hi ho ↦ (g.got.1 l hl).2.2 i hi (H.own _ ho)⟩, H.got.2⟩
  have disp : DispAt (XG C) σ' (scW C).lines (putAll d1 es) := g.disp.of_agree (fun q hq ↦ (shd q hq).2) (fun q hq ho ↦ (shd q hq).1 (H.own q ho)) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0))
    H.threads (fun i hi q hq ↦ ⟨kept q ((g.disp.tls i hi).2.2.2.2.2.1 q hq).1, fun ho ↦ ((g.disp.tls i hi).2.2.2.2.2.1 q hq).2.1 (H.own q ho)⟩)
    fun b hb ↦ ((H.live b).1 hb).elim (fun hb ↦ .inr fun q hq hs ↦ (shd q hs).1 (bl_own b hb hq).1) .inl
  have reads : ∀ q, PoolReads pE wE 2 cellW tbE (C scratchDtpoffLabel) d q → (XG C).Shared (scW C).lines d q := by
    rintro q ((h | h | h | h | h) | ⟨i, hi, h⟩)
    · exact .inl (.inl ⟨Nat.le_refl 2, .inl h⟩)
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inl (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr h)))
    · exact .inr (.inl (.inl (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inl ⟨i, hi, h⟩)))
  have word : ∀ i < 2, ∀ q, ThreadWord tbE i q → (XG C).Shared (scW C).lines d q := fun i hi q hq ↦ ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_thread (X := XG C) hi hq
  have ready : PoolReady σ' 2 pE wE cellW (scW C) (putAll d1 es) := ProverAsm.Runtime.PoolReady.of_agree_lines g.there.ready H.threads hla
    (fun i hi q hq ↦ kept q (g.disp.mapped q (word i hi q hq))) (fun q hq _ ↦ (shd q (reads q hq)).2) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0)) (fun b hb _ ↦ (H.live b).2 (.inr hb))
    (fun q _ ho ↦ .inl (H.own q ho)) (fun b hb ↦ ((H.live b).1 hb).elim (fun hb ↦ .inr fun i hi q hq hin ↦ by
      have hs : (XG C).Shared (scW C).lines d q := hq.elim (fun h ↦ .inr (.inr (.inr (.inl ⟨i, hi, h⟩)))) (word i hi q)
      exact (shd q hs).1 (bl_own b hb hin).1) .inl)
    fun q ⟨i, _, hi, hq⟩ ↦ (shd q (word i hi q (.inl hq))).2
  have start : StartReady σ' 2 tbE (putAll d1 es) := by
    have h1 : StartReady σ 2 tbE (putAll d1 es) := StartReady.of_agree g.there.start (fun _ q _ h ↦ kept q h) fun hT q hq ↦ (shd q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_ro (X := XG C) hT hq)).2
    unfold StartReady StartApart StartMem at h1 ⊢
    rw [H.threads.2]
    exact h1
  refine ⟨σ', putAll d1 es, ⟨?_, hla, hgot, disp, ⟨g.there.itE, ready, start, g.there.itRo, g.there.cellRo, g.there.constRo⟩, g.file.of_same fun r hr q hq ↦ hlow q (fixed_off hF hr hq).1,
    fun q hq ↦ kept q (g.some' q hq), fun q hq ↦ (same' q (fun ho ↦ by have := ownR ho; omega) (by unfold Area; omega)).trans (g.none' q hq), fun q ho ↦ g.own q (H.own q ho),
    fun q hq ↦ g.shared q ((iff q).1 hq), fun q hq ↦ g.writes q ((ProverX64V3Clmul.Mle.FillTab.Disp.W_congr harr q).1 hq)⟩, H.live, H.own, H.from', fun b hb ↦ ⟨?_, fun q hq ↦ ?_⟩, ?_, same, same', iff, H.threads⟩
  · exact H.inv.frame fun p ho ↦ out p fun e he hq ↦ (room_at e he hq).elim (fun ha ↦ by have := ownR (H.own p ho); unfold Area at ha; omega) fun ⟨b, hb, hq⟩ ↦ (bl_own b hb hq).2 ho
  · have := bl_at b hb
    omega
  · have h1 := bl_at b hb
    have h2 := in_nat hq (by omega)
    exact ⟨(bl_own b hb hq).2, fun hs ↦ (shd q ((iff q).1 hs)).1 (bl_own b hb hq).1, by omega, by omega⟩
  · refine putAll_in es d1 hw (hp.imp_of_mem fun {a b} ha hb h q h1 h2 ↦ ?_)
    have h1 := in_nat (r := (a.1, a.2.1)) h1 (room_top a ha)
    have h2 := in_nat (r := (b.1, b.2.1)) h2 (room_top b hb)
    unfold Apart at h
    dsimp only at h1 h2
    omega

/-- A region stays calm. -/
theorem Stepped.keep {σ' : RtState} {d' : DataMem} {bl : List (BitVec 64 × Nat)} {es : List Put} (s : Stepped C σ σ' d d' h bl es) {r : BitVec 64 × Nat} (hc : Calm' C σ d r) : Calm' C σ' d' r :=
  ⟨hc.1, fun q hq ↦ have ⟨h1, h2, h3⟩ := hc.2 q hq; ⟨fun ho ↦ h1 (s.own q ho), fun hs ↦ h2 ((s.shared q).1 hs), h3⟩⟩

/-- **Any bytes in `Area`**: a good state stays good when only bytes of `Area` change. -/
theorem Good.swap (hF : HostFacts G C) (hT : ThreadFacts C) (g : Good C σ d h) {d' : DataMem} (hs : ∀ q, ¬ Area q → d'.get? q = d.get? q) (kept : Kept d d') : Good C σ d' h := by
  have ownA : ∀ {q}, σ.own q → ¬ Area q := fun ho ha ↦ by have := own_at (g.own _ ho); unfold Area at ha; omega
  have shd : ∀ q, (XG C).Shared (scW C).lines d q → ¬ σ.own q ∧ d'.get? q = d.get? q := fun q hq ↦ ⟨(g.disp.own q hq).1, hs q (where_area hF hT (g.shared q hq))⟩
  have harr : 2 ≤ (XG C).T → ∀ q, InRange (XG C).wp (workerBytes * (XG C).T) q → d'.get? q = d.get? q :=
    fun hT q hq ↦ (shd q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_array hT hq)).2
  have iff := ProverX64V3Clmul.Mle.FillTab.Disp.shared_congr (X := XG C) (lines := (scW C).lines) harr
  have hla : LiveApart σ d' := ⟨g.apart.1, g.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ kept _ ((g.apart.2.2 b hb).1 i hi), (g.apart.2.2 b hb).2⟩⟩
  have hlow : ∀ q : BitVec 64, q.toNat < 0x5000000 → d'.get? q = d.get? q := fun q hq ↦ hs q fun ha ↦ by unfold Area at ha; omega
  have hth : SameThreads σ σ := ⟨rfl, rfl⟩
  have hgot : GotSlots σ d' := ⟨fun l hl ↦ ⟨(g.got.1 l hl).1.of_agree fun i hi ↦ hlow _ (by
      obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e, nat_add (by omega)]
      omega), (g.got.1 l hl).2⟩, g.got.2⟩
  have disp : DispAt (XG C) σ (scW C).lines d' := g.disp.of_agree (fun q hq ↦ (shd q hq).2) (fun q hq ↦ (shd q hq).1) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0))
    hth (fun i hi q hq ↦ ⟨kept q ((g.disp.tls i hi).2.2.2.2.2.1 q hq).1, ((g.disp.tls i hi).2.2.2.2.2.1 q hq).2.1⟩) fun b hb ↦ .inl hb
  have reads : ∀ q, PoolReads pE wE 2 cellW tbE (C scratchDtpoffLabel) d q → (XG C).Shared (scW C).lines d q := by
    rintro q ((h | h | h | h | h) | ⟨i, hi, h⟩)
    · exact .inl (.inl ⟨Nat.le_refl 2, .inl h⟩)
    · exact .inr (.inl (.inl (.inl h)))
    · exact .inr (.inl (.inl (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr h)))
    · exact .inr (.inl (.inl (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inl ⟨i, hi, h⟩)))
  have word : ∀ i < 2, ∀ q, ThreadWord tbE i q → (XG C).Shared (scW C).lines d q := fun i hi q hq ↦ ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_thread (X := XG C) hi hq
  have ready : PoolReady σ 2 pE wE cellW (scW C) d' := ProverAsm.Runtime.PoolReady.of_agree_lines g.there.ready hth hla
    (fun i hi q hq ↦ kept q (g.disp.mapped q (word i hi q hq))) (fun q hq _ ↦ (shd q (reads q hq)).2) (fun _ _ h ↦ absurd h (Nat.lt_irrefl 0)) (fun b hb _ ↦ hb)
    (fun q _ ho ↦ .inl ho) (fun b hb ↦ .inl hb) fun q ⟨i, _, hi, hq⟩ ↦ (shd q (word i hi q (.inl hq))).2
  have start : StartReady σ 2 tbE d' := StartReady.of_agree g.there.start (fun _ q _ h ↦ kept q h) fun hT q hq ↦ (shd q (ProverX64V3Clmul.Mle.FillTab.Disp.shared_of_ro (X := XG C) hT hq)).2
  exact ⟨g.inv.frame fun p ho ↦ hs p (ownA ho), hla, hgot, disp, ⟨g.there.itE, ready, start, g.there.itRo, g.there.cellRo, g.there.constRo⟩, g.file.of_same fun r hr q hq ↦ hlow q (fixed_off hF hr hq).1,
    fun q hq ↦ kept q (g.some' q hq), fun q hq ↦ (hs q (by unfold Area; omega)).trans (g.none' q hq), g.own,
    fun q hq ↦ g.shared q ((iff q).1 hq), fun q hq ↦ g.writes q ((ProverX64V3Clmul.Mle.FillTab.Disp.W_congr harr q).1 hq)⟩

/-- **The state of `TwoState.lean` with any data** is good. -/
theorem good_data [End] (hF : HostFacts G C) (hT : ThreadFacts C) {es : List Commit.Ent} (hD : Data es) : Good C sT (dT G C es) 0x10000510 :=
  (good_start hF hT).swap hF hT (fun _ h ↦ (dT_heap hD h).trans (dT_heap data_mle h).symm) fun q hq ↦ by
    by_cases h : q.toNat < 0x40001000
    · exact dT_some hD h
    · rw [dT_none data_mle (by omega)] at hq
      exact absurd hq (by simp)

/-! ## Words -/

end

/-- The `n` words of the function `f` at `a`. -/
def wput (a : BitVec 64) (n : Nat) (f : Nat → Nat) : Put := (a, 8 * n, fun i ↦ UInt8.ofNat (f (i / 8) / 256 ^ (i % 8)))

/-- The words of a list at `a`. -/
def lput (a : BitVec 64) (l : List Nat) : Put := wput a l.length fun k ↦ l.getD k 0

/-- The memory has the word. -/
theorem put_word {d : DataMem} {es : List Put} (hw : ∀ e ∈ es, ∀ i < e.2.1, d.get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)) {a : BitVec 64} {n : Nat} {f : Nat → Nat} (he : wput a n f ∈ es)
    {k : Nat} (hk : k < n) (hf : f k < 2 ^ 64) {o : Nat} (ho : o = 8 * k) : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 o) 8 (f k) :=
  wordAt_of_digits (by norm_num; exact hf) fun i hi ↦ by
    subst ho
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (hw _ he (8 * k + i) (show 8 * k + i < 8 * n by omega)).trans (congrArg some ?_)
    show UInt8.ofNat (f ((8 * k + i) / 8) / 256 ^ ((8 * k + i) % 8)) = _
    rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]

/-! ## The calls that dispatch and run the transcript -/

section
variable [Kraken.Labels] {G C : Label → Nat} {σ : RtState} {d : DataMem} {h B N R : Nat} {q : BitVec 64} {m : MachineData}
open ProverX64V3Clmul.KeccakGkr.Prove (TCallPre ImageOff)
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap psSize InRegions RcAt rcSize)

omit [Kraken.Labels] in
theorem rc_quiet : (∀ s ∈ busyStatics, s.1 ≠ ProverAsm.Statement.Keccak.rcLabel) ∧ ProverAsm.Statement.Keccak.rcLabel ∉ sharedLabels := by decide +kernel

theorem Good.rt (g : Good C σ d h) : RtAt (wrt B) σ d := ⟨⟨h, g.inv⟩, g.apart, g.got⟩

/-- **A stack in `Area`**: `N` bytes below RSP, which is `R`. -/
structure StackIn (m : MachineData) (N R : Nat) : Prop where
  rsp : rspOf m = BitVec.ofNat 64 R
  low : 0x20000000 + N ≤ R
  top : R + 8 ≤ 0x28000000

omit [Kraken.Labels] in
theorem StackIn.at (s : StackIn m N R) (hq : scratchRet m N q) : R - N ≤ q.toNat ∧ q.toNat < R + 8 := by
  have h1 := s.low
  have h2 := s.top
  unfold scratchRet at hq
  rw [s.rsp, show BitVec.ofNat 64 R - BitVec.ofNat 64 N = BitVec.ofNat 64 (R - N) from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, nat_ofNat (by omega), nat_ofNat (by omega), nat_ofNat (by omega)]; omega)] at hq
  have := rgN hq (by omega)
  omega

theorem Good.rtPre (hF : HostFacts G C) (g : Good C σ m.dmem h) (s : StackIn m N R) : RtPre (wrt B) N σ m := by
  have h1 := s.low
  have h2 := s.top
  have e : (rspOf m).toNat = R := by rw [s.rsp, BitVec.toNat_ofNat]; omega
  refine ⟨⟨by omega, by omega, fun i hi ↦ g.some' _ ?_⟩, ⟨h, g.inv⟩, g.apart, fun p hp ho ↦ ?_, g.got, fun l hl i hi hp ↦ ?_⟩
  · have := s.at (ProverAsm.Runtime.inRange_add hi)
    omega
  · have := s.at hp
    have := own_at (g.own p ho)
    omega
  · have := s.at hp
    obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

omit [Kraken.Labels] in
theorem apart_not {a b : BitVec 64 × Nat} (h : Apart a.1 a.2 b.1 b.2) (ha : a.1.toNat + a.2 ≤ 0x28000000) (hb : b.1.toNat + b.2 ≤ 0x28000000) (h1 : InRange a.1 a.2 q) : ¬ InRange b.1 b.2 q := fun h2 ↦ by
  have h1 := in_nat h1 ha
  have h2 := in_nat h2 hb
  unfold Apart at h
  omega

/-- **`TCallPre`**, the common premise of `prove_layer` and `open`. -/
theorem Good.tcall (hF : HostFacts G C) (hT : ThreadFacts C) (g : Good C σ m.dmem h) (s : StackIn m N R) (h16 : R % 16 = 8) (df : m.df = false) {ps : BitVec 64} {sp : Sponge} {pf : List UInt8}
    {os : List (List UInt8)} {hp : PsHeap} {rs : List (BitVec 64 × Nat)} (hps : ProverStateAt σ m.dmem ps sp pf os hp)
    (hc : ∀ r ∈ (ps, psSize) :: hp.blocks ++ rs, Calm' C σ m.dmem r ∧ (r.1.toNat + r.2 ≤ R - N ∨ R + 8 ≤ r.1.toNat))
    (ha : ((ps, psSize) :: hp.blocks ++ rs).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) : TCallPre (wrt B) N σ (XG C) (scW C).lines ps sp pf os hp rs m := by
  have h1 := s.low
  have h2 := s.top
  obtain ⟨hrc, -⟩ := g.file.table _ rc_table
  have rcw : ∀ {q}, InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize q → Win ProverAsm.Statement.Keccak.rcLabel q := fun h ↦ win_of0 hF (table_label rc_table) (by decide) h
  have rcl : ∀ {q}, InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun h ↦ win_low hF (rcw h)
  have hps' := (hc (ps, psSize) List.mem_cons_self).1
  have offs : ∀ r ∈ (ps, psSize) :: hp.blocks ++ rs, ∀ q, InRange r.1 r.2 q → ¬ scratchRet m N q := fun r hr q hq hs ↦ by
    obtain ⟨hc, ho⟩ := hc r hr
    have := in_nat hq hc.1
    have := s.at hs
    omega
  have gp : ∀ r ∈ (ps, psSize) :: hp.blocks ++ rs, GotApart r.1 r.2 := fun r hr ↦ got_free hF fun q hq ↦ by have := ((hc r hr).1.2 q hq).2.2; omega
  have inl : ∀ r ∈ hp.blocks, r ∈ (ps, psSize) :: hp.blocks ++ rs := fun r hr ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hr)
  have inr : ∀ r ∈ rs, r ∈ (ps, psSize) :: hp.blocks ++ rs := fun r hr ↦ List.mem_append_right _ hr
  have hpw := List.pairwise_append.1 ha
  have e : (rspOf m).toNat = R := by rw [s.rsp, BitVec.toNat_ofNat]; omega
  refine ⟨g.rtPre hF s, df, by rw [e]; exact h16, hps, hrc, fun r hr ↦ ?_, hpw.2.1, ?_, ?_, ?_, ?_, ?_, gp _ List.mem_cons_self, g.disp, ?_, fun _ ↦ g.there⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := hc r (inr r hr)
    exact ⟨by unfold NoWrap; omega, fun i hi ↦ g.some' _ (by have := (h2 _ (ProverAsm.Runtime.inRange_add hi)).2.2; omega)⟩
  · rintro p ⟨r, hr, hq⟩
    obtain ⟨⟨t, hcq⟩, -⟩ := hc r (inr r hr)
    have hq' := hcq p hq
    refine ⟨offs r (inr r hr) p hq, fun h ↦ by have := rcl h; omega, fun h ↦ apart_not (hpw.2.2 _ List.mem_cons_self r hr) hps'.1 t h hq, fun ⟨b, hb, h⟩ ↦
      apart_not (hpw.2.2 _ (List.mem_cons_of_mem _ hb) r hr) (hc b (inl b hb)).1.1 t h hq, hq'.1, got_byte hF (by omega)⟩
  · have key : ∀ r ∈ (ps, psSize) :: hp.blocks, ∀ p, InRange r.1 r.2 p → ¬ scratchRet m N p ∧ ¬ InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize p := fun r hr p hq ↦
      have hr := List.mem_append_left rs hr
      ⟨offs r hr p hq, fun h ↦ by have := rcl h; have := ((hc r hr).1.2 p hq).2.2; omega⟩
    rintro p (hq | ⟨r, hr, hq⟩)
    · exact key _ List.mem_cons_self p hq
    · exact key r (List.mem_cons_of_mem _ hr) p hq
  · have := part_at hF (table_label rc_table) (o := 0) (n := rcSize) (by decide)
    have e0 : (ProverAsm.Statement.TranscriptTier.rcAddr).toNat = _ := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans this.1
    unfold NoWrap
    omega
  · have := hps'.1
    unfold NoWrap
    dsimp only at this
    omega
  · rintro p (hq | hq)
    · have := rcl hq
      exact ⟨fun h ↦ by have := s.at h; omega, fun h ↦ by have := own_at (g.own p h); omega⟩
    · exact ⟨offs _ List.mem_cons_self p hq, (hps'.2 p hq).1⟩
  · rintro p (hq | hq | hq | ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩)
    · exact fun hs ↦ where_area hF hT (g.shared p hs) ⟨by have := s.at hq; omega, by have := s.at hq; omega⟩
    · exact fun hs ↦ where_win hF hT rc_quiet.1 rc_quiet.2 (rcw hq) (g.shared p hs)
    · exact (hps'.2 p hq).2.1
    · exact ((hc r (inr r hr)).1.2 p hq).2.1
    · exact ((hc r (inl r hr)).1.2 p hq).2.1

/-- **`ImageOff`**, the file's read-only objects at such a call. -/
theorem Good.imageOff (hF : HostFacts G C) (g : Good C σ m.dmem h) (s : StackIn m N R) {ps : BitVec 64} {hp : PsHeap} {rs : List (BitVec 64 × Nat)}
    (hc : ∀ r ∈ (ps, psSize) :: hp.blocks ++ rs, Calm' C σ m.dmem r) : ImageOff σ (XG C) (scW C).lines N ps rs hp m := by
  have h1 := s.low
  refine ⟨g.file, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  have hlow := (fixed_off hF hr hq).1
  have off : ∀ r ∈ (ps, psSize) :: hp.blocks ++ rs, ¬ InRange r.1 r.2 q := fun r hr h ↦ by have := ((hc r hr).2 q h).2.2; omega
  exact ⟨g.some' q (by omega), fun h ↦ by have := own_at (g.own q h); omega, fun h ↦ by have := s.at h; omega, fun ⟨r, hr, h⟩ ↦ off r (List.mem_append_right _ hr) h, off _ List.mem_cons_self,
    fun ⟨r, hr, h⟩ ↦ off r (List.mem_append_left _ (List.mem_cons_of_mem _ hr)) h, fun h ↦ g.writes q h r hr hq⟩

end

#guard_axioms good_start
#guard_axioms Good.step
#guard_axioms Good.tcall
#guard_axioms Good.imageOff

end ProverAsm.Witness.TwoState
