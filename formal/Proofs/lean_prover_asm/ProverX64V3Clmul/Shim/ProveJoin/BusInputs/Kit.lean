import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Next
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Grow
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Frees
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Room
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Walks
import ProverX64V3Clmul.Shim.ProveJoin.Rows.StageEnds
import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Runtime.X64.HoleOff
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The stretch from the commitment to the bus: its state and its steps

`Nw` is what each place of the stretch keeps: the kit's facts, the blocks `Xs` that the stretch has taken so far beside those of its start, `own0`, and that the frame outside `runL` and the blocks of the start are as
there. The lemmas take it over a walk, `malloc`, `free`, `memcpy` and the growth of a list.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step

open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.RawVec (ReservePreFor ReservePostFor)

set_option linter.unusedSectionVars false

/-- The frame's ranges that the stretch writes. -/
abbrev runL : List (Nat × Nat) := [(0, 64), (72, 128), (136, 152), (160, 168), (192, 200), (320, 344), (480, 584), (1264, 1336), (1344, 1416), (1712, 1736)]

/-- The blocks of the list `l` but `b`. -/
theorem perm_out {b : BitVec 64 × Nat} {l l' own0 : List (BitVec 64 × Nat)} (hp : l.Perm (b :: l')) (hn : (l ++ own0).Nodup) : ∀ c ∈ l' ++ own0, c ∈ l ++ own0 ∧ c ≠ b := fun c hc ↦ by
  have hq : (l ++ own0).Perm (b :: (l' ++ own0)) := hp.append_right own0
  have h1 := hq.nodup_iff.mp hn
  exact ⟨hq.mem_iff.mpr (List.mem_cons_of_mem _ hc), fun e ↦ (List.nodup_cons.mp h1).1 (e ▸ hc)⟩

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
  (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)

/-- **What each place of the stretch keeps.** -/
structure Nw (f : Nat) (Xs : List (BitVec 64 × Nat)) (σ' : RtState) (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st.data
  nd : (Xs ++ own0).Nodup
  mem : ∀ b ∈ Xs ++ own0, b ∈ own
  frame : FrSame m0 runL d0 st.data.dmem
  blocks : OwnSame own0 d0 st.data.dmem
  reach : Reaches s0 st

/-- **The ends of the stretch**: a refused allocation of its own, by the call's name and its return, or one of a function that it calls. -/
structure Ends (k : Nat) (R : MachineState → Prop) : Prop where
  null : ∀ c ∈ [("malloc", 3756), ("malloc", 3769), ("malloc", 4271), (allocL, 4371), (allocL, 4439), (allocL, 4503), ("malloc", 4570), ("malloc", 4599)], ∀ st', RefusedExit st' →
    AnsweredVia s0 c.1 (Host.addrOf (k + c.2)) (· = 0) (fun _ _ ↦ True) st' → R st'
  stop : ∀ l ∈ [tablesL, reserveL], ∀ c st', Reaches s0 c → c.pc = Kraken.label! l → Reaches c st' → Runtime.AllocAbort st' → R st'

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own0 Xs Xs' : List (BitVec 64 × Nat)} {d0 : DataMem} {k f n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

theorem Nw.perm (N : Now f Xs σ' own st) (h : Xs'.Perm Xs) : Now f Xs' σ' own st :=
  have hq := h.append_right own0
  ⟨N.kept, hq.nodup_iff.mpr N.nd, fun b hb ↦ N.mem b (hq.mem_iff.mp hb), N.frame, N.blocks, N.reach⟩

/-- A block that is no longer named. -/
theorem Nw.forget (N : Now f Xs σ' own st) {b : BitVec 64 × Nat} (h : Xs.Perm (b :: Xs')) : Now f Xs' σ' own st :=
  have hq := h.append_right own0
  ⟨N.kept, (List.nodup_cons.mp (hq.nodup_iff.mp N.nd)).2, fun c hc ↦ N.mem c (perm_out h N.nd c hc).1, N.frame, N.blocks, N.reach⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- Ranges of the frame that are in `runL`. -/
def inRun (L : List (Nat × Nat)) : Bool := L.all fun r ↦ Nat.ble r.2 r.1 || runL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

omit H in
theorem frame_step {L : List (Nat × Nat)} {d d' : DataMem} (h : FrSame m0 runL d0 d) (h' : FrSame m0 L d d') (hl : inRun L = true) : FrSame m0 runL d0 d' :=
  (h.trans h').mono (by
    show ((runL ++ L).all _) = true
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨by decide, hl⟩)

/-- **After a walk that writes the frame alone.** -/
theorem Nw.walk (N : Now 2936 Xs σ' own st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st'.data)
    (hl : (e.lim.all fun p ↦ Nat.beq p.1 0) = true) (hr : inRun (frOf e.lim) = true) : Now f Xs σ' own st' ∧ OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem := by
  have h := G.held H N.kept hl
  have h' : OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem := fun b hb ↦ h b (N.mem b hb)
  exact ⟨⟨hk, N.nd, N.mem, frame_step N.frame G.frame hr, fun b hb q hq ↦ (h' b (List.mem_append_right _ hb) q hq).trans (N.blocks b hb q hq), G.reach⟩, h'⟩

/-- **After a walk that writes the frame, and the bytes `lo` to `hi` of region 1**, which is in the block `b`. -/
theorem Nw.write (N : Now 2936 Xs σ' own st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own st'.data)
    {b : BitVec 64 × Nat} (hb : b ∈ Xs) {a : BitVec 64} {z lo hi u : Nat} (h0 : rs[0]? = some (a, z)) (ha : a = b.1 + BitVec.ofNat 64 u) (hz : u + hi ≤ b.2)
    (hl : (e.lim.all fun p ↦ Nat.beq p.1 0 || (Nat.beq p.1 1 && Nat.ble lo p.2.1 && Nat.ble p.2.2 hi)) = true) (hr : inRun (frOf e.lim) = true) :
    Now f Xs σ' own st' ∧ (∀ c ∈ Xs ++ own0, c ≠ b → ∀ q, InRange c.1 c.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ i < b.2, (i < u + lo ∨ u + hi ≤ i) → st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  have hbo := N.mem b (List.mem_append_left _ hb)
  obtain ⟨-, hw, -, -, hpos, hlt⟩ := own_live N.kept hbo
  have hw' : b.1.toNat + b.2 ≤ 2 ^ 64 := hw
  have key : ∀ q, ¬ scratchRet m0 S q → (q.toNat < b.1.toNat + (u + lo) ∨ b.1.toNat + (u + hi) ≤ q.toNat) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hx ↦ G.off q hq fun p hp h1 a' z' ha' hin ↦ by
    have := List.all_eq_true.mp hl p hp
    simp only [h1, Nat.beq_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h0.symm.trans ha'))
    by_cases hn : u < b.2
    · have e1 : a.toNat = b.1.toNat + u := by rw [ha]; exact toNat_add_ofNat _ _ (by omega)
      omega
    · omega
  have oth : ∀ c ∈ Xs ++ own0, c ≠ b → ∀ q, InRange c.1 c.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun c hc hne q hq ↦ key q (N.kept.own_stk H (N.mem c hc) hq) (by
    by_contra hx
    exact hne (own_eq N.kept (N.mem c hc) hbo hq ((inRange_iff hw).mpr (by omega))))
  have hd : ∀ c ∈ own0, c ≠ b := fun c hc e ↦ (List.nodup_append.mp N.nd).2.2 b hb c hc e.symm
  refine ⟨⟨hk, N.nd, N.mem, frame_step N.frame G.frame hr, fun c hc q hq ↦ (oth c (List.mem_append_right _ hc) (hd c hc) q hq).trans (N.blocks c hc q hq), G.reach⟩, oth, fun i hi hx ↦ ?_⟩
  have e1 : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
  exact key _ (N.kept.own_stk H hbo (inRange_lt' hi)) (by omega)

omit H in
/-- **After a call** that kept the blocks `Xs'`. -/
theorem Nw.after {σ'' : RtState} {own'' : List (BitVec 64 × Nat)} {l : Label} {L : List (Nat × Nat)} {kp : List (BitVec 64 × Nat)} {V : BitVec 64 → Prop} (N : Now f Xs σ' own st) (A : After m0 rw s0 st l L kp st' V)
    (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own'' st'.data) (hn : (Xs' ++ own0).Nodup) (hm : ∀ b ∈ Xs' ++ own0, b ∈ own'') (hkp : ∀ b ∈ own0, b ∈ kp) (hl : inRun L = true) :
    Now 2936 Xs' σ'' own'' st' :=
  ⟨hk, hn, hm, frame_step N.frame A.frame hl, fun b hb q hq ↦ (A.blocks b (hkp b hb) q hq).trans (N.blocks b hb q hq), A.reach⟩

/-- **`malloc(n)`**: null, or a new block. -/
theorem Nw.malloc (hmal : MallocSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! "malloc") (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n)
    (null : ∀ st', reg st'.data .rax = 0 → Host.refuses → After m0 rw s0 st "malloc" [] own st' → ∀ σ'', KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own st'.data → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' own'', reg st'.data .rax ≠ 0 → MallocAligned n (reg st'.data .rax) → Now 2936 ((reg st'.data .rax, n) :: Xs) σ'' own'' st' → After m0 rw s0 st "malloc" [] own st' →
      OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine malloc_step H hmal hSr N.kept hpc hdi h0 N.reach fun st' σ'' own' hc hk A ↦ ?_
  rcases hc with ⟨hz, rfl, why⟩ | ⟨hz, hal, rfl⟩
  · exact null st' hz why A σ'' hk
  · have hn := List.nodup_cons.mp (own_nodup hk)
    exact cont st' σ'' _ hz hal (N.after A hk (List.nodup_cons.mpr ⟨fun h ↦ hn.1 (N.mem _ h), N.nd⟩) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (N.mem b h))
      (fun b hb ↦ N.mem b (List.mem_append_right _ hb)) rfl) A fun b hb ↦ A.blocks b (N.mem b hb)

/-- **`free`** of the block `b`. -/
theorem Nw.free (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! "free") {b : BitVec 64 × Nat} (hb : Xs.Perm (b :: Xs')) (hdi : reg st.data .rdi = b.1)
    (cont : ∀ st' σ'' own'', Now 2936 Xs' σ'' own'' st' → After m0 rw s0 st "free" [] (own.filter (· ∉ [b])) st' → OwnSame (Xs' ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have out := perm_out hb N.nd
  have hf : ∀ c ∈ Xs' ++ own0, c ∈ own.filter (· ∉ [b]) := fun c hc ↦ List.mem_filter.mpr ⟨N.mem c (out c hc).1, by simpa using (out c hc).2⟩
  refine free_step H hfree hSr N.kept (N.mem b (List.mem_append_left _ (hb.mem_iff.mpr List.mem_cons_self))) hpc hdi N.reach fun st' σ'' hk A ↦ ?_
  exact cont st' σ'' _ (N.after A hk (List.nodup_cons.mp ((hb.append_right own0).nodup_iff.mp N.nd)).2 hf (fun c hc ↦ hf c (List.mem_append_right _ hc)) rfl) A fun c hc ↦ A.blocks c (hf c hc)

/-- **`__rust_alloc(n, 8)`**: null, or a new block. -/
theorem Nw.alloc (hal : RustAllocSpec rt Sr) (hHole : HoleOff rt) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! allocL) (hdi : (reg st.data .rdi).toNat = n) (hsi : (reg st.data .rsi).toNat = 8) (h0 : 0 < n)
    (null : ∀ st', reg st'.data .rax = 0 → Host.refuses → After m0 rw s0 st allocL [] own st' → ∀ σ'', KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' own st'.data → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' own'', reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 → Now 2936 ((reg st'.data .rax, n) :: Xs) σ'' own'' st' → After m0 rw s0 st allocL [] own st' →
      OwnSame (Xs ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := N.kept
  refine rt_step H (hal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, ⟨3, hsi⟩, h2⟩) N.reach fun m' ⟨⟨σ'', hp, hc⟩, hdf⟩ ↦ ?_
  rw [hdi, hsi] at hc
  have hh : HoleKept st.data m' := fun p hq _ ↦ hHole _ _ hp.2.1 p hq
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv, why⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact null st' hx why (hf ▸ ha) σ'' hk
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      have A := hf ▸ ha
      have hn := List.nodup_cons.mp (own_nodup hk)
      exact cont st' σ'' _ hx hal (N.after A hk (List.nodup_cons.mpr ⟨fun h ↦ hn.1 (N.mem _ h), N.nd⟩) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (N.mem b h))
        (fun b hb ↦ N.mem b (List.mem_append_right _ hb)) rfl) A fun b hb ↦ A.blocks b (N.mem b hb)

/-- **`memcpy(b + o, b', n)`** between two of the stretch's blocks. -/
theorem Nw.copy (hcpy : MemcpySpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! "memcpy") {b b' : BitVec 64 × Nat} (hb : b ∈ Xs) (hb' : b' ∈ Xs) (hne : b ≠ b') {o : Nat} (h0 : 0 < n)
    (ho : o + n ≤ b.2) (hn : n ≤ b'.2) (hdi : reg st.data .rdi = b.1 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = b'.1) (hdx : (reg st.data .rdx).toNat = n)
    (cont : ∀ st', Now 2936 Xs σ' own st' → After m0 rw s0 st "memcpy" [] (own.filter (· ∉ [b])) st' → (∀ i < n, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 (o + i)) = st.data.dmem.get? (b'.1 + BitVec.ofNat 64 i)) →
      (∀ c ∈ Xs ++ own0, c ≠ b → ∀ q, InRange c.1 c.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ i < b.2, (i < o ∨ o + n ≤ i) → st'.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have mb := N.mem b (List.mem_append_left _ hb)
  have mb' := N.mem b' (List.mem_append_left _ hb')
  have out : ∀ c ∈ Xs ++ own0, c ≠ b → c ∈ own.filter (· ∉ [b]) := fun c hc h ↦ List.mem_filter.mpr ⟨N.mem c hc, by simpa using h⟩
  have hd : ∀ c ∈ own0, c ≠ b := fun c hc e ↦ (List.nodup_append.mp N.nd).2.2 b hb c hc e.symm
  obtain ⟨-, hw, -, -, hpos, hlt⟩ := own_live N.kept mb
  obtain ⟨hm', -⟩ := own_live N.kept mb'
  refine copy_step H hcpy hSr N.kept hpc N.reach mb mb' hne h0 ho hn hdi hsi hdx fun st' hk A hc hs ↦ ?_
  refine cont st' (N.after A hk N.nd N.mem (fun c hc ↦ out c (List.mem_append_right _ hc) (hd c hc)) rfl) A (fun i hi ↦ ?_) (fun c hc h ↦ A.blocks c (out c hc h)) fun i hi hx ↦ ?_
  · have := copied_get (fun i hi ↦ hm' i (by omega)) hc i hi
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have hw' : b.1.toNat + b.2 ≤ 2 ^ 64 := hw
    refine hs b mb _ (inRange_lt' hi) fun hin ↦ ?_
    obtain ⟨wn, -⟩ := inRange_part hw ho h0
    have e1 : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := toNat_add_ofNat _ _ (by omega)
    have e2 : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have := (inRange_iff wn).mp hin
    omega

omit H in
/-- The growth of a list of pairs that the verifier's `do_reserve_and_handle` gives. -/
theorem reserve_any (hgrow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16) : ∀ h m, ReservePreFor 16 8 false rt Sr σ' h m → h.cap.toNat ≤ (reg m .rsi).toNat + (reg m .rdx).toNat → (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 52 →
    (reg m .rcx).toNat = (if false then 8 else 16) → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor 16 8 rt Sr σ' h m st.data) ∨ Runtime.AllocAbort st) ⟨m, Kraken.label! reserveL⟩ := fun h m h1 h2 h3 h4 ↦
  (hgrow σ' h m ⟨⟨h1, h4⟩, by unfold ProverAsm.Runtime.X64.ReserveVerifier.GrowFits; omega⟩).mono fun _ hs ↦ hs.imp_right fun hs ↦ .of_stop (hs.2 trivial)

/-- **The growth of a list of pairs**: the `RawVec` `v` at offset `o`, with `len` pairs in use, for `add` more. -/
theorem Nw.grow (hgrow : ProverAsm.Runtime.X64.ReserveVerifier.ReserveAllocSpec rt Sr 16) (hSr : Sr + 2888 + 112 ≤ S) (E : Ends s0 k R) (N : Now 2944 Xs σ' own st) (hpc : st.pc = Kraken.label! reserveL) {o len add : Nat} {v : VecHdr} {Ys : List (BitVec 64 × Nat)}
    (hp : Xs.Perm (v.block 16 ++ Ys)) (ho : o + 16 ≤ 2888) (w1 : WordAt st.data.dmem (fr m0 o) 8 v.cap.toNat) (w2 : WordAt st.data.dmem (fr m0 (o + 8)) 8 v.ptr.toNat) (hl : len ≤ v.cap.toNat) (hadd : v.cap.toNat ≤ len + add) (hfew : len + add < 2 ^ 52)
    (hdi : reg st.data .rdi = fr m0 o) (hsi : (reg st.data .rsi).toNat = len) (hdx : (reg st.data .rdx).toNat = add) (hcx : (reg st.data .rcx).toNat = 16) (hr : inRun [(o, o + 16)] = true)
    (cont : ∀ st' σ'' own'' (v' : VecHdr), Now 2936 (v'.block 16 ++ Ys) σ'' own'' st' → After m0 rw s0 st reserveL [(o, o + 16)] (own.filter (· ∉ v.block 16)) st' → WordAt st'.data.dmem (fr m0 o) 8 v'.cap.toNat → WordAt st'.data.dmem (fr m0 (o + 8)) 8 v'.ptr.toNat →
      len + add ≤ v'.cap.toNat → v'.cap.toNat < 2 ^ 60 → (∀ i < 16 * len, st'.data.dmem.get? (v'.ptr + BitVec.ofNat 64 i) = st.data.dmem.get? (v.ptr + BitVec.ofNat 64 i)) → OwnSame (Ys ++ own0) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hv : ∀ b ∈ v.block 16, b ∈ Xs := fun b hb ↦ hp.mem_iff.mpr (List.mem_append_left _ hb)
  have hn1 : (v.block 16 ++ (Ys ++ own0)).Nodup := by
    rw [← List.append_assoc]
    exact (hp.append_right own0).nodup_iff.mp N.nd
  have out : ∀ c ∈ Ys ++ own0, c ∈ own.filter (· ∉ v.block 16) := fun c hc ↦ List.mem_filter.mpr ⟨N.mem c ((hp.append_right own0).mem_iff.mpr (by rw [List.append_assoc]; exact List.mem_append_right _ hc)),
    by simpa using fun h ↦ (List.nodup_append.mp hn1).2.2 c h c hc rfl⟩
  have src : Mapped st.data.dmem v.ptr (16 * len) := fun i hi ↦ by
    by_cases h0 : v.cap = 0
    · rw [h0] at hl
      have : len = 0 := by simpa using hl
      omega
    · have hm : (v.ptr, 16 * v.cap.toNat) ∈ v.block 16 := by
        rw [VecHdr.block, ite_eq_right h0]
        exact List.mem_singleton_self _
      exact (own_live N.kept (N.mem _ (List.mem_append_left _ (hv _ hm)))).1 i (by simp only; omega)
  refine grow_any H (la := false) (reserve_any hgrow) hSr N.kept hpc N.reach (fun st' h1 h2 ↦ E.stop reserveL (by simp) st st' N.reach hpc h1 h2) ho w1 w2 (fun b hb ↦ N.mem b (List.mem_append_left _ (hv b hb))) hl hadd hfew hdi hsi hdx hcx (fun h ↦ by cases h)
    fun st' σ'' v' hk A w1' w2' hc hb _ hby ↦ ?_
  have hn := own_nodup hk
  have hq : (v'.block 16 ++ (Ys ++ own0)).Nodup := by
    obtain ⟨a1, -, a3⟩ := List.nodup_append.mp hn
    exact List.nodup_append.mpr ⟨a1, (List.nodup_append.mp hn1).2.1, fun c hc c' hc' ↦ a3 c hc c' (out c' hc')⟩
  refine cont st' σ'' _ v' (N.after A hk (by rw [List.append_assoc]; exact hq) (fun b hb ↦ ?_) (fun b hb ↦ out b (List.mem_append_right _ hb)) hr) A w1' w2' hc (by omega) (fun i hi ↦ copied_get src hby i hi) fun c hc ↦ A.blocks c (out c hc)
  rw [List.append_assoc] at hb
  exact (List.mem_append.mp hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (out b h)

end

#guard_axioms Nw.grow
#guard_axioms Nw.alloc
#guard_axioms Nw.copy
#guard_axioms Nw.write
#guard_axioms Nw.malloc
#guard_axioms Nw.free

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
