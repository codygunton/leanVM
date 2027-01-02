module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps
public import ProverX64V3Clmul.Runtime.StopIn
public import ProverAsm.Runtime.X64.StageStop

/-!
# The walk of a function that allocates: callees that hand out or grow a block

- `Eff.gain`: a callee that returns with new blocks, as a contract with `LiveSwap` and `Fresh` says it.
- `Swapped`, `Eff.swap`: a callee that gives a block for others. `GrownVec`: a list that grew; `GrownVec.of`: the growing functions' contracts give it.
- `HAt.grow`: a call of a function that grows a list, `HAt.reserve` of `do_reserve_and_handle`. `HAt.tailFree`: the end of a function that tail-calls `free`.
- `SubEnd`: a refused allocation inside a callee, by the callee's name.
-/

namespace ProverX64V3Clmul.Whir.Open.HeapWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub)
open ProverAsm.Statement.TranscriptTier (LiveSwap VecHdr)
open ProverAsm.Statement.RawVec (GrownPost RawVecAt)

@[expose] public section

/-- **The block `c'` is given for the blocks `old`**, by a call from `m` to `m'` that writes `W`: the runtime goes to some `σ'`, which owns only what it owned, what was no data memory and bytes of
`old`; `c'` is made of such bytes and is no other live block, and it replaces `old` among the live blocks. -/
def Swapped [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (W : BitVec 64 → Prop) (old : List (BitVec 64 × Nat)) (c' : BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∃ σ', RtPostRel rt S σ σ' (fun q ↦ W q ∨ InRegions old q) (InRegions old) m m' ∧ (∀ q, σ'.own q → HeapBase σ m old q) ∧ LiveSwap σ σ' old [c'] ∧
    (∀ q, InRange c'.1 c'.2 q → HeapBase σ m old q) ∧ ¬(c' ∈ σ.live ∧ c' ∉ old) ∧ m'.df = false

/-- **The `RawVec` `h` at RDI grown**: as `GrownPost` says it, with the live blocks as a set. The new capacity has `C`, and the block holds the first `keep` elements. -/
def GrownVec [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (C : Nat → Prop) (keep : Nat) (m m' : MachineData) : Prop :=
  ∃ h' : VecHdr, Swapped rt S σ (InRange (reg m .rdi) 16) (h.block size) (h'.ptr, size * h'.cap.toNat) m m' ∧ RawVecAt m'.dmem (reg m .rdi) h' ∧ C h'.cap.toNat ∧
    size * h'.cap.toNat < 2 ^ 63 ∧ h'.ptr.toNat % align = 0 ∧ BytesAt m'.dmem h'.ptr (bytesOf m.dmem h.ptr (size * keep))

end

public section

section
variable [Kraken.Labels] {x : Fx} {new kp nw : List (BitVec 64 × Nat)} {d d' : MachineData} {Sg : Nat}

/-- **The effect of a call that hands out the blocks `nw`** and writes `G`, bytes that the function may write. -/
theorem Eff.gain (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ σ' : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d)
    (hdf : d.df = false) {G : BitVec 64 → Prop} (hpost : RtPost x.rt Sg σ σ' G d d') (hng : NoGift σ σ' d) (hl : LiveSwap σ σ' [] nw)
    (hf : ∀ c ∈ nw, ProverAsm.Statement.Commit.X64.Fresh Sg σ σ' d d' c.1 c.2) (hG : ∀ q, G q → x.St q ∨ ∃ c ∈ new, InRange c.1 c.2 q) (hdf' : d'.df = false) :
    Eff x new (nw ++ new) d d' G := by
  have hob : ∀ {q}, σ.own q ∨ (d.dmem.get? q).isNone → HeapBase x.σ0 x.m0 x.gv q := fun h ↦ h.elim (hh.own _) hh.none
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv (nw ++ new) [] σ' d' := by
    refine hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) (fun q hq ↦ (hG q hq).elim .inr fun ⟨c, hc, h⟩ ↦ .inl (hh.base c hc q h))
      (fun _ h ↦ h.elim) (fun q _ ho ↦ hob (hng q ho)) (fun b ↦ ?_) (fun b hb q hq ↦ ?_) (fun b hb h ↦ ?_) fun _ h ↦ by cases h
    · rw [hl b, hh.live b, List.mem_append]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      tauto
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨i, hi, rfl⟩ := exists_off hq
        exact hob (((hf b hb).1.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id)
      · exact hh.base b hb q hq
    · rcases List.mem_append.mp hb with hb | hb
      · exact (hf b hb).2.2 ((hh.live b).mpr (.inl h))
      · exact hh.fresh b hb h
  exact Eff.rt hx hr hS hh hdf hpost hh' hdf' (fun _ h ↦ h) fun _ h ↦ List.mem_append_right _ h

omit [Kraken.Labels] in
/-- Bytes that were moved, as a list. -/
theorem moved_bytes {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hm : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome) : BytesAt d' b (NativeRustcX64.bytesOf d a n) := fun i hi ↦ by
  have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
  rw [h i hi']
  have := hm i hi'
  cases he : d.get? (a + BitVec.ofNat 64 i) with
  | none => rw [he] at this; cases this
  | some v =>
    have he' : d[a + BitVec.ofNat 64 i]? = some v := he
    simp [NativeRustcX64.bytesOf, he']

/-- **The effect of a call that gives the block `c'` for the blocks `old`**, which are the function's, and writes `W`. -/
theorem Eff.swap (hx : Ok x) (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : Sg + x.F ≤ x.S) {σ : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) (hdf : d.df = false)
    {W : BitVec 64 → Prop} {old : List (BitVec 64 × Nat)} {c' : BitVec 64 × Nat} (h : Swapped x.rt Sg σ W old c' d d') (hold : ∀ c ∈ old, c ∈ new) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ∉ old)
    (hW : ∀ q, W q → x.St q) : Eff x kp (c' :: kp) d d' (fun q ↦ W q ∨ InRegions old q) ∧ ∀ y ∈ kp, y ≠ c' := by
  obtain ⟨σ', hpost, hno, hl, hbs, hfr, hdf'⟩ := h
  have hob : ∀ {q}, HeapBase σ d old q → HeapBase x.σ0 x.m0 x.gv q := fun h ↦ by
    rcases h with h | h | ⟨c, hc, h⟩
    · exact hh.own _ h
    · exact hh.none h
    · exact hh.base c (hold c hc) _ h
  have hh' : Heap x.rt x.σ0 x.m0 x.St x.gv (c' :: kp) [] σ' d' := by
    refine hh.call hpost (fun _ h ↦ h) (fun q hq ↦ .inl (LibcWitness.scratch_scratchRet ((hx.low hr hS).1 hq).1)) (fun q hq ↦ hq.elim (fun h ↦ .inr (hW q h)) fun h ↦ .inl (hob (.inr (.inr h))))
      (fun q h ↦ hob (.inr (.inr h))) (fun q _ ho ↦ hob (hno q ho)) (fun y ↦ ?_) (fun y hy q hq ↦ ?_) (fun y hy h ↦ ?_) fun _ h ↦ by cases h
    · rw [hl y, hh.live y, List.mem_singleton, List.mem_cons, hk y]
      have hf := fun h ↦ hh.fresh y (hold y h)
      tauto
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hob (hbs q hq)
      · exact hh.base y ((hk y).mp hy).1 q hq
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hfr ⟨(hh.live y).mpr (.inl h), fun ho ↦ hh.fresh y (hold y ho) h⟩
      · exact hh.fresh y ((hk y).mp hy).1 h
  refine ⟨Eff.rt (kp := kp) hx hr hS hh hdf hpost hh' hdf' (fun y hy ↦ ((hk y).mp hy).1) fun _ h ↦ List.mem_cons_of_mem _ h, fun y hy e ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (hk y).mp hy
  exact hfr (e ▸ ⟨hh.mem_live h1, h2⟩)

/-- **A block given for one or for none**, from the exact list of the live blocks. -/
theorem Swapped.of {rt : Runtime} {σ σ' : RtState} {W : BitVec 64 → Prop} {old : List (BitVec 64 × Nat)} {c' : BitVec 64 × Nat}
    (hpost : RtPostRel rt Sg σ σ' (fun q ↦ W q ∨ InRegions old q) (InRegions old) d d') (hlv : LiveApart σ d.dmem) (hold : ∀ c ∈ old, c ∈ σ.live) (h1 : old = [] ∨ ∃ b, old = [b])
    (hl : σ'.live = c' :: old.foldl List.erase σ.live) (hmv : ProverAsm.Statement.TranscriptTier.Moved Sg σ σ' d d' old [c']) (hno : ∀ q, W q → ¬ σ'.own q) (hdf' : d'.df = false) : Swapped rt Sg σ W old c' d d' := by
  refine ⟨σ', hpost, fun q hq ↦ ?_, fun y ↦ ?_, fun q hq ↦ ?_, fun ⟨hc, hnc⟩ ↦ ?_, hdf'⟩
  · rcases hpost.2.2.2.2.1 q hq with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd hq (hno q h)
    · exact .inr (.inr h)
  · rw [hl, List.mem_cons, List.mem_singleton]
    rcases h1 with rfl | ⟨b, rfl⟩
    · rw [List.foldl_nil]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      tauto
    · rw [List.foldl_cons, List.foldl_nil, mem_live_erase hlv (hold _ (List.mem_singleton_self _)), List.mem_singleton]
      tauto
  · rcases hmv with h | h
    · exact .inr (.inr ⟨_, h ▸ List.mem_singleton_self _, hq⟩)
    · obtain ⟨i, hi, rfl⟩ := exists_off hq
      exact ((h _ (List.mem_singleton_self _)).2.2 i hi).1
  · have hH := (hmv.resolve_left fun e ↦ hnc (e ▸ List.mem_singleton_self _)) _ (List.mem_singleton_self _)
    have hm := hlv.2.2 _ hc
    have h1 := hm.2.2.2.2.1
    rcases (hH.2.2 0 h1).1 with h | h | ⟨c, hb, h⟩
    · exact hlv.1 _ hc 0 h1 h
    · have := hm.1 0 h1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact live_not_both hlv hc (hold c hb) (fun e ↦ hnc (e ▸ hb)) (inRange_lt h1) h

omit [Kraken.Labels] in
theorem block_cases (h : VecHdr) (size : Nat) : (h.cap = 0 ∧ h.block size = []) ∨ (h.cap ≠ 0 ∧ h.block size = [(h.ptr, size * h.cap.toNat)]) := by
  by_cases h0 : h.cap = 0
  · exact .inl ⟨h0, ite_eq_left h0⟩
  · exact .inr ⟨h0, ite_eq_right h0⟩

/-- **A list that grew, from the contract of the growing functions.** -/
theorem GrownVec.of {rt : Runtime} {σ : RtState} {size align keep : Nat} {h : VecHdr} {C : Nat → Prop} (hpost : GrownPost size align rt Sg σ h C keep d d') (hlv : LiveApart σ d.dmem)
    (hold : ∀ c ∈ h.block size, c ∈ σ.live) (hC : ∀ n, C n → 0 < n) : GrownVec size align rt Sg σ h C keep d d' := by
  obtain ⟨σ', h', hpost, hv, hcp, hsz, hal, -, hby, hl, hmv, hno, -, -, hdf'⟩ := hpost
  have h0' : h'.cap ≠ 0 := fun e ↦ by have := hC _ hcp; rw [e] at this; exact absurd this (by decide)
  rw [show h'.block size = [(h'.ptr, size * h'.cap.toNat)] from ite_eq_right h0'] at hl hmv
  exact ⟨h', .of hpost hlv hold ((block_cases h size).imp (·.2) fun h ↦ ⟨_, h.2⟩) hl hmv (fun q hq ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩) hdf', hv, hcp, hsz, hal, hby⟩

omit [Kraken.Labels] in
/-- Bytes moved. -/
theorem bytes_moved {d d' : DataMem} {a b : BitVec 64} {n : Nat} (h : BytesAt d' b (bytesOf d a n)) (hm : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome) :
    ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hl : i < (NativeRustcX64.bytesOf d a n).length := by simpa [NativeRustcX64.bytesOf] using hi
  rw [h i hl]
  have := hm i hi
  cases he : d.get? (a + BitVec.ofNat 64 i) with
  | none => rw [he] at this; cases this
  | some v =>
    have he' : d[a + BitVec.ofNat 64 i]? = some v := he
    simp [NativeRustcX64.bytesOf, he']

end

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new kp : List (BitVec 64 × Nat)} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 st' : MachineState}

/-! ## A refused allocation inside a callee -/

/-- **A possible run from `s` enters `l`, and ends at `st` at a refused allocation.** -/
@[expose] def SubEnd (l : Label) (s st : MachineState) : Prop := ∃ c, Reaches s c ∧ c.pc = Kraken.Labels.label! l ∧ Reaches c st ∧ Runtime.AllocAbort st

theorem SubEnd.pre {l : Label} {s0 s st : MachineState} (h0 : Reaches s0 s) (h : SubEnd l s st) : SubEnd l s0 st := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, h0.trans h1, h2⟩

theorem SubEnd.of {l : Label} {s : MachineState} {R : MachineState → Prop} (hpc : s.pc = Kraken.Labels.label! l) (h : Eventually (step1 Host.exe) (fun st ↦ R st ∨ Runtime.AllocAbort st) s) :
    Eventually (step1 Host.exe) (fun st ↦ R st ∨ SubEnd l s st) s :=
  (eventually_reaches h).mono fun _ ⟨h, hr⟩ ↦ h.imp_right fun h ↦ ⟨s, .refl _, hpc, hr, h⟩

/-- A step, then one that may end inside the callee. -/
theorem SubEnd.bind {l : Label} {s : MachineState} {Q R : MachineState → Prop} (h1 : Eventually (step1 Host.exe) Q s)
    (h2 : ∀ st, Q st → Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ SubEnd l st st') st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ SubEnd l s st') s :=
  (eventually_reaches h1).bind fun st ⟨hq, hr⟩ ↦ (h2 st hq).mono fun _ h ↦ h.imp_right (.pre hr)

theorem SubEnd.bind2 {l : Label} {s : MachineState} {Q R : MachineState → Prop} (h1 : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ SubEnd l s st) s)
    (h2 : ∀ st, Q st → Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ SubEnd l st st') st) : Eventually (step1 Host.exe) (fun st' ↦ R st' ∨ SubEnd l s st') s :=
  (eventually_reaches h1).bind fun st ⟨hq, hr⟩ ↦ hq.elim (fun hq ↦ (h2 st hq).mono fun _ h ↦ h.imp_right (.pre hr)) fun h ↦ .done _ (.inr h)

omit [Host] in
/-- **The regions of a cut that has no block's**: each that is written is the caller's. -/
theorem Regs.onlyWr (h : Regs x A new g) (hb : ∀ r b n, r ∈ A.born → (A.regions g)[r]? = some (b, n) → In x.Wr b n) : Regs x A kp g :=
  { h with get := fun r b n hr hb' ↦ (h.get r b n hr hb').imp_right fun ⟨h, _⟩ ↦ ⟨h, .inl (hb r b n h hb')⟩ }

omit [Host] in
theorem Regs.noblk (h : Regs x A new g) (hb : A.born = []) : Regs x A kp g := h.onlyWr fun _ _ _ h ↦ by rw [hb] at h; cases h

/-! ## A list that grows -/

/-- A part of the frame above the callee's stack. -/
theorem HAt.frame_rng (h : HAt x k A new P g st) (hx : Ok x) {d : MachineData} (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) {Sg o n : Nat} (hS : Sg + x.F ≤ x.S) (h8 : 8 ≤ o) (hn : o + n ≤ x.F) {q : BitVec 64}
    (hq : InRange (g 17 + BitVec.ofNat 64 o) n q) : x.St q ∧ ¬ scratchRet d Sg q ∧ InLim (A.envAt k g st.data) [(0, o, o + n)] q := by
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (_, n)) hq
  simp only at hi
  rw [shift_add]
  obtain ⟨h1, h2⟩ := hx.frameB h.at2.fixed (i := o + i) (by omega)
  have hb := hx.fb h.at2.fixed
  have hrs := hx.rsp
  have hrm := hx.room
  have hbase : (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) := by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl
  refine ⟨.inl (hx.fr h1), fun hs ↦ ?_, _, List.mem_singleton_self _, _, _, hbase, by show (g 17).toNat + o ≤ _; omega, by show _ < (g 17).toNat + (o + n); omega⟩
  have e : (rspOf d).toNat = (g 17).toNat := by rw [hr, toNat_sub (by omega)]; omega
  unfold scratchRet at hs
  have := (rspOf d).isLt
  rw [inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hs
  omega

/-- **A part of the frame as a callee's argument**: it is mapped, off the callee's stack, not the runtime's, and apart from the GOT slots. -/
theorem HAt.frame_reg (h : HAt x k A new P g st) (hx : Ok x) {d : MachineData} {σ : RtState} (hh : Heap x.rt x.σ0 x.m0 x.St x.gv new [] σ d) (hdf : d.df = false)
    (hr : rspOf d = rspOf x.m0 - BitVec.ofNat 64 x.F) {Sg o n : Nat} (hS : Sg + x.F ≤ x.S) (h8 : 8 ≤ o) (hn : o + n ≤ x.F) (h0 : 0 < n) :
    Mapped d.dmem (g 17 + BitVec.ofNat 64 o) n ∧ ProverAsm.Statement.Commit.X64.Regions σ d Sg [(g 17 + BitVec.ofNat 64 o, n)] := by
  have ha := fun q hq ↦ h.frame_rng hx hr hS h8 hn (q := q) hq
  have hp : Hp x new d := ⟨⟨σ, hh⟩, hdf⟩
  have hfb := hx.frameB h.at2.fixed (i := o) (by omega)
  have hfx := hx.fb h.at2.fixed
  have hrs := hx.rsp
  have hrm := hx.room
  have haw : NoWrap (g 17 + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [hfb.2]; omega
  refine ⟨fun i hi ↦ (hp.mapped (hx.st _ (ha _ (inRange_lt hi)).1).1).2, fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.mp hr'
  exact ⟨⟨haw, ChunkWalk.apart_of h0 (by omega) fun i hi j hj e ↦ (ha _ (inRange_lt hi)).2.1 (by rw [e]; exact inRange_lt hj)⟩, fun i hi ho ↦ (hx.st _ (ha _ (inRange_lt hi)).1).1 (hh.own _ ho),
    fun l hl i hi hq ↦ (hx.st _ (ha _ hq).1).2 l hl i hi rfl⟩

/-- **A call of a function that grows a list** at `a`, whose blocks `old` are the function's; `kp` are the other blocks, and the cut's regions are parts of them. -/
theorem HAt.grow (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Stp : MachineState → Prop} {S0 size align keep : Nat} (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) {a : BitVec 64} (hrdi : reg st1.data .rdi = a) (haw : NoWrap a 16) {clim : List (Nat × Nat × Nat)}
    (ha : ∀ q, InRange a 16 q → x.St q ∧ ¬ scratchRet st1.data S0 q ∧ InLim (A.envAt k g st.data) clim q) {hd : VecHdr} (hv : RawVecAt st1.data.dmem a hd)
    {C : Nat → Prop} (hrun : ∀ σ, ProverAsm.Statement.RawVec.GrowOnePreFor size x.rt S0 σ hd st1.data → LiveApart σ st1.data.dmem → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf st1.data ∧ rspOf st.data = rspOf st1.data + 8#64 ∧ GrownVec size align x.rt S0 σ hd C keep st1.data st.data) ∨ Stp st) ⟨st1.data, Kraken.Labels.label! l⟩)
    (hkeep : keep ≤ hd.cap.toNat) {old : List (BitVec 64 × Nat)} (hcb : hd.block size = old) (hold : ∀ c ∈ old, c ∈ new) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ∉ old) (hRk : Regs x A kp g) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim clim resM = true)
    {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) (h' : VecHdr), Hp x ((h'.ptr, size * h'.cap.toNat) :: kp) d2 → RawVecAt d2.dmem a h' → C h'.cap.toNat → size * h'.cap.toNat < 2 ^ 63 → h'.ptr.toNat % align = 0 →
      (∀ y ∈ kp, y ≠ (h'.ptr, size * h'.cap.toNat)) → (∀ i < size * keep, d2.dmem.get? (h'.ptr + BitVec.ofNat 64 i) = st1.data.dmem.get? (hd.ptr + BitVec.ofNat 64 i)) →
      Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange a 16 q ∨ InRegions old q) → Same x new st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B ((h'.ptr, size * h'.cap.toNat) :: kp) (gC σ res resM (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res resM (A.envAt k g st.data) d2) d2 ∧
        P' ((h'.ptr, size * h'.cap.toNat) :: kp) (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res resM (A.envAt k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  have hok' := hok
  simp only [callC, Bool.and_eq_true] at hok'
  obtain ⟨hp1, hl⟩ := h.leaf hx hm (by have := hok'.1.1.1; simp only [callOk2, Bool.and_eq_true] at this; exact this.1.1.1.1.2)
    (by simpa only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] using hok'.1.2)
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hm hs
  obtain ⟨c1, c2⟩ := hx.callee hr hS hh hdf
  have hlv := fun c hc ↦ hh.mem_live (hold c hc)
  have hsub : ∀ y ∈ kp, y ∈ new := fun y hy ↦ ((hk y).mp hy).1
  have hoff : ∀ q, InRegions old q → (¬ x.Fr q ∧ ¬ x.Rd q) ∧ ¬ x.Wr q ∧ ∀ y ∈ kp, ¬ InRange y.1 y.2 q := fun q ⟨c, hc, hq⟩ ↦ by
    have := hx.base_off (hp1.byte (hold c hc) hq).2
    exact ⟨⟨fun hf ↦ this.1 (.inl (hx.fr hf)), this.2⟩, fun hw ↦ this.1 (.inr hw), fun y hy hq' ↦ hh.off_block (hh.mem_live (hsub y hy)) (hlv c hc) (fun e ↦ ((hk y).mp hy).2 (e ▸ hc)) hq' hq⟩
  have hcl := fun c hc ↦ hh.rtAt.2.1.2.2 c (hlv c hc)
  have hSnw : NoWrap (rspOf st1.data - BitVec.ofNat 64 S0) (S0 + 8) := by
    have := c1.1.1; have := c1.1.2.1
    unfold NoWrap; rw [toNat_sub c1.1.1]; omega
  have hlast : hd.cap ≠ 0 → (hd.ptr, size * hd.cap.toNat) ∈ old := fun h0 ↦ by rw [← hcb, show hd.block size = [_] from ite_eq_right h0]; exact List.mem_singleton_self _
  have hpre : ProverAsm.Statement.RawVec.GrowOnePreFor size x.rt S0 σr hd st1.data := by
    refine ⟨c2, c1, by rw [hrdi]; exact hv, ?_, fun b hb ↦ ?_, ⟨fun r hr' ↦ ?_, ?_⟩, ?_, fun l hl i hi hq ↦ ?_⟩
    · by_cases h0 : hd.cap = 0
      · rw [h0]; show size * 0 < _; omega
      · exact Nat.lt_trans (hcl _ (hlast h0)).2.2.2.1 (by decide)
    · rw [hcb] at hb
      exact ⟨hlv b hb, (hcl b hb).1, (hcl b hb).2.1⟩
    · rw [hcb, hrdi] at hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact haw
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hSnw
        · exact (hcl r hr').2.1
    · rw [hcb, hrdi]
      have e1 : Apart a 16 (ProverAsm.Statement.TranscriptTier.stackRegion st1.data S0).1 (ProverAsm.Statement.TranscriptTier.stackRegion st1.data S0).2 :=
        ChunkWalk.apart_of (by decide) (by show 0 < S0 + 8; omega) fun i hi j hj e ↦ (ha _ (inRange_lt hi)).2.1 (e ▸ inRange_lt hj)
      refine List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, List.pairwise_cons.mpr ⟨fun c hc ↦ ?_, ?_⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact e1
        · exact ChunkWalk.apart_of (by show 0 < 16; decide) (hcl c hc).2.2.2.2.1 fun i hi j hj e ↦ (hx.base_off (hp1.byte (hold c hc) (inRange_lt hj)).2).1 (e ▸ (ha _ (inRange_lt hi)).1)
      · exact ChunkWalk.apart_of (by show 0 < S0 + 8; omega) (hcl c hc).2.2.2.2.1 fun i hi j hj e ↦
          (hx.base_off (hp1.byte (hold c hc) (inRange_lt hj)).2).1 (.inl (e ▸ (hx.low hr hS).2 (inRange_lt (a := rspOf st1.data - BitVec.ofNat 64 S0) hi)))
      · rw [← hcb]
        by_cases h0 : hd.cap = 0
        · rw [show hd.block size = [] from ite_eq_left h0]; exact .nil
        · rw [show hd.block size = [_] from ite_eq_right h0]; exact List.pairwise_singleton _ _
    · rintro p ⟨r, hr', hp'⟩ ho
      obtain rfl := List.mem_singleton.mp hr'
      rw [hrdi] at hp'
      exact (hx.st p (ha p hp').1).1 (hh.own p ho)
    · rw [hrdi] at hq
      exact (hx.st _ (ha _ hq).1).2 l hl i hi rfl
  refine h.call hx hm hpc (Pc := fun m ↦ m = st1.data) (Qc := fun m m' ↦ m = st1.data ∧ GrownVec size align x.rt S0 σr hd C keep m m')
    (fun m hm ↦ by subst hm; exact (hrun σr hpre hh.rtAt.2.1).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, rfl, h3⟩) rfl hi hok (kp := kp) hsub hRk
    (W := fun q ↦ InRange a 16 q ∨ InRegions old q) (fun q hq ↦ ?_) fun d2 hq ↦ ?_
  · rcases hq with hq | hq
    · exact .inl (ha q hq).2.2
    obtain ⟨h1, hw, h2⟩ := hoff q hq
    refine .inr ⟨h1.1, h1.2, fun r b n hr hb hq' ↦ ?_⟩
    rcases hRk.get r b n hr hb with ⟨-, -, -, -, hR⟩ | ⟨-, ⟨-, -, hR⟩ | ⟨y, hy, hR⟩⟩ <;> obtain ⟨j, hj, rfl⟩ := exists_off (b := (b, n)) hq'
    · exact h1.2 (hR j hj)
    · exact hw (hR j hj)
    · exact h2 y hy (hR.in_ hj)
  · obtain ⟨h', hsw, e1, e2, e3, e4, e5⟩ := hq.2
    rw [hrdi, hcb] at hsw
    rw [hrdi] at e1
    obtain ⟨hE, e6⟩ := Eff.swap hx hr hS hh hdf hsw hold hk fun q hq ↦ (ha q hq).1
    refine ⟨_, hE, ?_⟩
    have hno : ∀ {q}, Live x kp q → ¬ InRegions old q := fun hq hc' ↦ by
      obtain ⟨h1, hw, h2⟩ := hoff _ hc'
      rcases hq with hq | hq | ⟨y, hy, hq⟩
      · exact h1.2 hq
      · exact hw hq
      · exact h2 y hy hq
    have hsm : Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange a 16 q ∨ InRegions old q) := fun q hq hn ↦
      (hE.same q (.inr hq) fun h ↦ hn (.inr h)).trans (hl q (hq.imp_right (Or.imp_right fun ⟨y, hy, h⟩ ↦ ⟨y, hsub y hy, h⟩)) fun h ↦ hn (.inl h))
    have hby := bytes_moved e5 fun i hi ↦ by
      have h0 : hd.cap ≠ 0 := fun e ↦ by rw [e] at hkeep; have : keep = 0 := Nat.le_zero.mp hkeep; rw [this] at hi; omega
      exact (hcl _ (hlast h0)).1 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hkeep))
    obtain ⟨b1, b2, b3⟩ := hB d2 h' hE.hp e1 e2 e3 e4 e6 hby hsm hl
    exact ⟨b1, b2, fun _ ↦ b3⟩

/-- **A call of `do_reserve_and_handle`** for the `RawVec` at `a`, whose block `c` is the function's. -/
theorem HAt.reserve (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Stp : MachineState → Prop} {S0 size align : Nat} (hlib : Runtime.ReserveStopFor Stp l size align x.rt S0) (hS : S0 + x.F ≤ x.S)
    (hs : S.reg .rsp = some (.ptr 0 0)) {a : BitVec 64} (hrdi : reg st1.data .rdi = a) (haw : NoWrap a 16) {clim : List (Nat × Nat × Nat)}
    (ha : ∀ q, InRange a 16 q → x.St q ∧ ¬ scratchRet st1.data S0 q ∧ InLim (A.envAt k g st.data) clim q) {hd : VecHdr} (hv : RawVecAt st1.data.dmem a hd)
    (h0 : hd.cap ≠ 0) (hle : (reg st1.data .rsi).toNat ≤ hd.cap.toNat) (had : 0 < (reg st1.data .rdx).toNat) (hge : hd.cap.toNat ≤ (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat)
    (hfew : (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat < 2 ^ 52) (hcx : (reg st1.data .rcx).toNat = align) (hr8 : (reg st1.data .r8).toNat = size)
    {c : BitVec 64 × Nat} (hcb : (hd.ptr, size * hd.cap.toNat) = c) (hc : c ∈ new) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ≠ c) (hRk : Regs x A kp g) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM lim : List (Nat × Nat × Nat)} (hok : callC x.F σ res A B S lim clim resM = true)
    {P' : List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ (d2 : MachineData) (h' : VecHdr), Hp x ((h'.ptr, size * h'.cap.toNat) :: kp) d2 → RawVecAt d2.dmem a h' →
      (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat ≤ h'.cap.toNat → size * h'.cap.toNat < 2 ^ 63 → h'.ptr.toNat % align = 0 → (∀ y ∈ kp, y ≠ (h'.ptr, size * h'.cap.toNat)) →
      (∀ i < size * (reg st1.data .rsi).toNat, d2.dmem.get? (h'.ptr + BitVec.ofNat 64 i) = st1.data.dmem.get? (hd.ptr + BitVec.ofNat 64 i)) →
      Same x kp st.data.dmem d2.dmem (fun q ↦ InLim (A.envAt k g st.data) lim q ∨ InRange a 16 q ∨ InRange c.1 c.2 q) →
      Same x new st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) →
      Regs x B ((h'.ptr, size * h'.cap.toNat) :: kp) (gC σ res resM (A.envAt k g st.data) d2) ∧ AliasOk k B (gC σ res resM (A.envAt k g st.data) d2) d2 ∧
        P' ((h'.ptr, size * h'.cap.toNat) :: kp) (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ new', HAt x k B new' (P' new') (gC σ res resM (A.envAt k g st.data) st2.data) st2) ∨ Stp st2) st1 := by
  have hbk : hd.block size = [c] := (ite_eq_right h0 : hd.block size = _).trans (by rw [hcb])
  refine h.grow hx hm hpc hS hs hrdi haw (fun q hq ↦ ⟨(ha q hq).1, (ha q hq).2.1, (ha q hq).2.2⟩) hv (C := fun n ↦ (reg st1.data .rsi).toNat + (reg st1.data .rdx).toNat ≤ n)
    (keep := (reg st1.data .rsi).toNat) (align := align) (fun σr hpre hla ↦ ?_) hle hbk (fun y hy ↦ by obtain rfl := List.mem_singleton.mp hy; exact hc) (fun y ↦ by rw [hk y, List.mem_singleton]) hRk hi hok
    fun d2 h' e1 e2 e3 e4 e5 e6 e7 e8 e9 ↦ hB d2 h' e1 e2 e3 e4 e5 e6 e7 (fun q hq hn ↦ e8 q hq fun h ↦ hn (h.imp_right (Or.imp_right fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h))) e9
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpre
  exact (hlib σr hd _ ⟨p1, p2, p3, hle, p5, fun _ ↦ ⟨hcx, hr8⟩, p6, p7, p8⟩ hge hfew).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, .of h3 hla (fun c hc ↦ (p5 c hc).1) fun n hn ↦ by omega⟩

/-! ## The end with `free` -/

/-- **The check of a leaf that jumps to `free`**: RSP is at the return address, and the saved registers are the caller's. -/
@[expose] def tailOk (F : Nat) (A : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  S.reg .rsp == some (.ptr 0 F) && [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q ↦ S.reg q == some (.var q.idx)) && writesWithin S ((0, 0, F) :: lim) &&
    lim.all fun q ↦ A.born.contains q.1 && Nat.ble q.2.2 (sizeAt A.toCut q.1)

/-- **The end of a function that jumps to `free`** with its block `c`. -/
theorem HAt.tailFree (h : HAt x k A new P g st) (hx : Ok x) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Kraken.Labels.label! "free") {S0 : Nat}
    (hlib : FreeSpec x.rt S0) (hS : S0 ≤ x.S) {c : BitVec 64 × Nat} (hc : c ∈ new) (hrdi : reg st1.data .rdi = c.1) (hk : ∀ y, y ∈ kp ↔ y ∈ new ∧ y ≠ c)
    {lim : List (Nat × Nat × Nat)} (hok : tailOk x.F A S lim = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ st2.pc = retOf x.m0 ∧ rspOf st2.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st2.data.regs.get64 r = x.m0.regs.get64 r) ∧
      Hp x kp st2.data ∧ Same x kp st.data.dmem st2.data.dmem (InLim (A.envAt k g st.data) lim) ∧ Same x kp st1.data.dmem st2.data.dmem (fun _ ↦ False) ∧
      SameOutside x.m0.dmem st2.data.dmem (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q)) st1 := by
  simp only [tailOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain ⟨hp1, hl⟩ := h.leaf hx hm h3 h4
  have ho := h.outside hx hm h3 h4
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hrs := hx.rsp
  have hr : rspOf st1.data = rspOf x.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ h1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 x.F = _
    rw [Env.base_eq (show (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) from by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl), BitVec.ofInt_natCast]
    exact h.at2.fixed.base
  have hsv : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = x.m0.regs.get64 r := fun r hr' ↦ (hm.regs r _ (h2 r (calleeSaved_mem hr'))).trans (h.at2.fixed.regs r)
  have hscr : ∀ {q}, scratchRet st1.data S0 q → scratchRet x.m0 x.S q := fun {q} hq ↦ by
    rw [hx.scrR]
    unfold scratchRet at hq
    rw [hr, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at hq
    omega
  have hretq : ∀ i < 8, scratchRet x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 i) ∧ ¬ scratch x.m0 x.S (rspOf x.m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hx.scrR, hx.scr, toNat_add_ofNat _ _ (by omega)]
    omega
  have hret0 : ∀ {d : DataMem}, SameOutside x.m0.dmem d (fun q ↦ x.σ0.own q ∨ scratch x.m0 x.S q ∨ x.Wr q ∨ (x.m0.dmem.get? q).isNone ∨ InRegions x.gv q) →
      ∀ i < 8, d.get? (rspOf x.m0 + BitVec.ofNat 64 i) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 i) := fun hd i hi ↦ by
    obtain ⟨e1, e2⟩ := hretq i hi
    have e3 := (hx.st _ (.inl e1)).1
    exact hd _ fun h ↦ by
      rcases h with h | h | h | h | h
      · exact e3 (.inl h)
      · exact e2 h
      · exact hx.wr _ h e1
      · exact e3 (.inr (.inl h))
      · exact e3 (.inr (.inr h))
  have hret : retOf st1.data = retOf x.m0 := by
    unfold retOf
    rw [hr, loadInt_congr (hret0 ho)]
  have hst : ∀ {q}, scratchRet st1.data S0 q → ¬ HeapBase x.σ0 x.m0 x.gv q := fun hq ↦ (hx.st _ (.inl (hscr hq))).1
  have c1 : RtPre x.rt S0 σr st1.data := by
    refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦ (hp1.mapped (hst (inRange_lt hi))).2⟩, hh.rtAt.1, hh.rtAt.2.1, fun q hq ho ↦ hst hq (hh.own q ho), hh.rtAt.2.2, fun l hl i hi hq ↦ ?_⟩
    exact (hx.st _ (.inl (hscr hq))).2 l hl i hi rfl
  have hlv := hh.mem_live hc
  have hcl := hh.rtAt.2.1.2.2 c hlv
  have hsub : ∀ y ∈ kp, y ∈ new := fun y hy ↦ ((hk y).mp hy).1
  have hfree : FreePre x.rt S0 σr c.2 st1.data := ⟨c1, .inr (by
    rw [hrdi]
    exact ⟨hlv, hcl.1, hcl.2.1, fun i hi hq ↦ (hx.base_off (hp1.byte hc (inRange_lt hi)).2).1 (.inl (hscr hq))⟩)⟩
  have hrun := hlib σr c.2 st1.data ⟨hfree, by rw [hr]; exact hx.al, hdf⟩
  rw [← hpc] at hrun
  refine hrun.mono fun st2 ⟨e1, e2, ⟨σ', ha, _⟩, hdf'⟩ ↦ ?_
  rw [hrdi] at ha
  obtain ⟨-, hpost, hlive⟩ := ha.resolve_left fun h ↦ (hp1.size hc).2.2.1 h.1
  have hh' := hh.free hx.st hc hpost hlive (fun q hq ↦ .inl (hscr (LibcWitness.scratch_scratchRet hq))) hk (txt' := []) fun _ h ↦ by cases h
  have hp2 : Hp x kp st2.data := ⟨⟨σ', hh'⟩, hdf'⟩
  have hsm : ∀ q, ¬ σr.own q → ¬ scratch st1.data S0 q → ¬ InRange c.1 c.2 q → (st1.data.dmem.get? q).isSome → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q q1 q2 q3 q4 ↦
    hpost.2.2.2.1 q fun h ↦ by
      rcases h with h | h | h | h
      · exact q1 h
      · exact q2 h
      · exact q3 h
      · rw [Option.isNone_iff_eq_none.mp h] at q4; cases q4
  have hs2 : Same x kp st1.data.dmem st2.data.dmem fun _ ↦ False := fun q hq _ ↦ by
    have hq' : Live x new q := hq.imp_right (Or.imp_right fun ⟨y, hy, h⟩ ↦ ⟨y, hsub y hy, h⟩)
    refine hsm q (fun ho ↦ ?_) (fun hs ↦ hx.live_off hp1 hq' (hscr (LibcWitness.scratch_scratchRet hs))) (fun hc' ↦ ?_) (hp1.live hx hq')
    · rcases hq with hq | hq | ⟨y, hy, hq⟩
      · exact (hx.rd q hq).1 (hh.own q ho)
      · exact (hx.st q (.inr hq)).1 (hh.own q ho)
      · exact (hh.blk (hsub y hy) hq).2 ho
    · rcases hq with hq | hq | ⟨y, hy, hq⟩
      · exact (hx.base_off (hp1.byte hc hc').2).2 hq
      · exact (hx.base_off (hp1.byte hc hc').2).1 (.inr hq)
      · exact hh.off_block (hh.mem_live (hsub y hy)) hlv ((hk y).mp hy).2 hq hc'
  refine ⟨e1.trans hret, by rw [e2, hr], fun r hr' ↦ (hpost.1.regs r hr').trans (hsv r hr'), hp2, fun q hq hn ↦ (hs2 q hq id).trans
    (hl q (hq.imp_right (Or.imp_right fun ⟨y, hy, h⟩ ↦ ⟨y, hsub y hy, h⟩)) hn), hs2, fun q hq ↦ ?_⟩
  by_cases hb : HeapBase x.σ0 x.m0 x.gv q
  · exact absurd (hb.imp_right fun hb ↦ .inr (.inr hb)) hq
  by_cases hst' : x.St q
  · have hns : ¬ scratch x.m0 x.S q := fun h' ↦ hq (.inr (.inl h'))
    refine (hsm q (fun h ↦ hb (hh.own q h)) (fun h ↦ hns ?_) (fun h ↦ hb (hp1.byte hc h).2) (hp1.mapped hb).2).trans (ho q hq)
    unfold scratch at h
    rw [hr, inRange_iff (by rw [toNat_sub (by omega)]; omega), toNat_sub (by omega)] at h
    rw [hx.scr]; omega
  · exact hh'.mem hb hst'

end

end

end ProverX64V3Clmul.Whir.Open.HeapWalk
