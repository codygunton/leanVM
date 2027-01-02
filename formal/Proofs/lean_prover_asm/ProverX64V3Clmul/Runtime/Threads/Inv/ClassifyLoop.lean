import ProverX64V3Clmul.Runtime.Threads.Inv.Cls
import ProverX64V3Clmul.Runtime.Threads.Inv.Classify
import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimCallStep
import ProverX64V3Clmul.Runtime.Threads.Pool.Loads
import ProverX64V3Clmul.Runtime.Threads.Drain.Run

/-!
# `Classified.ev` at the workers' loop, on the x86 classification (`Inv/Cls.lean`)

- `ev_load63`: **the load of the generation in the spin** (W 63, `movq (%r14), %r12`), at `idle`. The view agrees with
  the state on its private bytes (`SmAg`), and `Cls.th` puts the loop frame and `CURRENT` among them. From any such
  view the move reads the generation into R12, writes nothing and changes no other register. So it is `Ev .idle`: it
  stays `idle` if it read the remembered generation (R13), and otherwise goes to `gated`, remembering what it read.
  `LoopOk` carries over (`loopOk_of`) because the view agrees with the state on the frame and `CURRENT`.
- `ev_join201`: **the join** (W 201, `lock cmpxchgq %rcx, 256(%r14)`), at `gated`: a locked step on memory (`direct`).
  Where the entry word held RAX (not closed: the table's `PlaceFact`) it now holds RCX = RAX + 1 (`Sets`) and the
  worker is at `take`. Otherwise memory is as it was and the worker stays `gated` (`Q`'s locked disjunct). It adds the
  premise that the entry word is off the thread's private bytes (`hpe`, the layout's).

Named premises, not facts of the state: the generation's word is mapped in the view (`hmap`; a load from unmapped
memory has no step in Kraken's semantics, where `AllS` is `False` at an error, so the case is vacuous there, but that
lemma is owed); the loop's directive is not the library's (`hnl`, from `LibOffInstr`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverX64V3Clmul.DispKit (instrAt)
open Gen (Ph)

/-- `Gen.wdN` is `wordOf`. -/
theorem wdN_wordOf (d : DataMem) (a : BitVec 64) : ∀ n, Gen.wdN (fun q ↦ d.get? q) a n = wordOf d a n
  | 0 => by simp [Gen.wdN, wordOf]
  | n + 1 => by
    rw [Gen.wdN, wdN_wordOf d a n]
    simp [wordOf, List.range_succ, List.sum_append]

/-- A word read from memories that agree on its 8 bytes. -/
theorem wordAt_of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < 8, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) (hw : WordAt d a 8 n) :
    WordAt d' a 8 n :=
  ⟨fun j hj ↦ by rw [h j hj]; exact hw.1 j hj, by rw [← hw.2]; exact wordOf_congr fun j hj ↦ h j hj⟩

/-- **A memory that agrees with a loop state's on the thread's private bytes agrees on its 72-byte frame.** -/
theorem frame_agree {L : PoolLayout} {tb : BitVec 64} {s : MachineState} {d : DataMem} (hth : LoopTh L tb s)
    (hag : ∀ q, x64Pv L tb q → d.get? q = s.data.dmem.get? q) :
    ∀ o, o + 8 ≤ 72 → ∀ j < 8, d.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj ↦ by
  obtain ⟨i, -, hi, htb, hst, -⟩ := hth
  exact hag _ ⟨i, hi, htb, .inr (.inr (.inl (hst _ (by
    have e : rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j - rspOf s.data = BitVec.ofNat 64 (o + j) := by
      rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.ofNat_add]
    simp only [InRange, e, BitVec.toNat_ofNat]
    omega))))⟩

/-- **The frame word `[rsp+64]` still holds R13** in a state with the same RSP and R13 whose memory agrees with the
loop state's on the thread's private bytes. -/
theorem frR_of {L : PoolLayout} {tb : BitVec 64} {s l : MachineState} (hfr : FrR s) (hth : LoopTh L tb s)
    (h13 : reg l.data .r13 = reg s.data .r13) (hsp : rspOf l.data = rspOf s.data)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q) : FrR l := by
  unfold FrR
  rw [hsp, h13]
  exact wordAt_of_agree (fun j hj ↦ frame_agree hth hag 64 (by omega) j hj) hfr

/-- **The worker's record is read alike** in a state with the same RSP whose memory agrees with the loop state's on
the thread's private bytes. -/
theorem recOf_of {L : PoolLayout} {tb : BitVec 64} {s l : MachineState} (hth : LoopTh L tb s)
    (hsp : rspOf l.data = rspOf s.data)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q) : recOf L l = recOf L s := by
  unfold recOf
  rw [hsp, wordOf_congr fun j hj ↦ frame_agree hth hag 8 (by omega) j hj]

/-- **The loop state's record is its thread's** (`LoopTh`: the number `[rsp+8]`). -/
theorem recOf_th {L : PoolLayout} {tb : BitVec 64} {s : MachineState} (hth : LoopTh L tb s) :
    ∃ i, 0 < i ∧ i < L.T ∧ L.tb i = tb ∧ recOf L s = L.record i := by
  obtain ⟨i, h0, hi, htb, -, -, h8, -⟩ := hth
  exact ⟨i, h0, hi, htb, by unfold recOf; rw [h8.2]⟩

/-- **The count's bounds carry over** to a state with the same RSP whose memory agrees with the loop state's on the
thread's private bytes (the count is among them: `x64Pv`'s record words). -/
theorem cntIn_of {L : PoolLayout} {tb : BitVec 64} {s l : MachineState} {lo hi : Nat} (hc : CntIn L lo hi s)
    (hth : LoopTh L tb s) (hsp : rspOf l.data = rspOf s.data)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q) : CntIn L lo hi l := by
  obtain ⟨c, hw, h1, h2⟩ := hc
  obtain ⟨i, h0, hi', htb, hr⟩ := recOf_th hth
  refine ⟨c, ?_, h1, h2⟩
  rw [recOf_of hth hsp hag]
  refine wordAt_of_agree (fun j hj ↦ hag _ ⟨i, hi', htb, .inr (.inr (.inr ⟨h0, ?_⟩))⟩) hw
  rw [hr]
  have e : L.record i + BitVec.ofNat 64 j - L.record i = BitVec.ofNat 64 j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [InRange, e, BitVec.toNat_ofNat]; omega

/-- **A state's loop facts carry over to a state with the same R14, R15, RBX, RBP and RSP whose memory agrees with
it on the thread's private bytes** (the loop frame and `CURRENT` are among them by `LoopTh`). -/
theorem loopOk_of [Host] {L : PoolLayout} {m0 : DataMem} {tb : BitVec 64} {s l : MachineState}
    (hok : LoopOk L m0 s) (hth : LoopTh L tb s) (h14 : reg l.data .r14 = reg s.data .r14)
    (h15 : reg l.data .r15 = reg s.data .r15) (hbx : reg l.data .rbx = reg s.data .rbx)
    (hbp : reg l.data .rbp = reg s.data .rbp) (hsp : rspOf l.data = rspOf s.data)
    (hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q) : LoopOk L m0 l := by
  have hfr := frame_agree hth hag
  have hrec := recOf_of hth hsp hag
  obtain ⟨i, -, hi, htb, hst, htl, -⟩ := hth
  obtain ⟨h14s, h15s, hbxs, hbps, hmap, ⟨n, len, hn, hlen, hlt⟩, ⟨a, ha, hc, h2⟩⟩ := hok
  refine ⟨h14.trans h14s, by rw [h15, hsp]; exact h15s, hbx.trans hbxs, hbp.trans hbps, fun j hj ↦ ?_,
    ⟨n, len, ?_, hlen, hlt⟩, ⟨a, ?_, ?_, by rw [hrec]; exact h2⟩⟩
  · rw [hsp, hag _ ⟨i, hi, htb, .inr (.inr (.inl (hst _ (by
      have e : rspOf s.data + BitVec.ofNat 64 j - rspOf s.data = BitVec.ofNat 64 j := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      simp only [InRange, e, BitVec.toNat_ofNat]; omega))))⟩]
    exact hmap j hj
  · rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfr 8 (by omega) j hj) hn
  · rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfr 16 (by omega) j hj) ha
  · rw [hrec]
    refine wordAt_of_agree (fun j hj ↦ hag _ ⟨i, hi, htb, .inl (htl a ha _ ?_)⟩) hc
    have e : BitVec.ofNat 64 a + BitVec.ofNat 64 j - BitVec.ofNat 64 a = BitVec.ofNat 64 j := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [InRange, e, BitVec.toNat_ofNat]; omega

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- At a place of the loop the table's reading is that of the first directive there. -/
private theorem lk_first {k J : Nat} (hp : Placed wCode k) (hJ : J < wCode.length) {j0 : Nat}
    (hf : loopIdx k (Host.addrOf (k + J)) = some j0) : lk j0 = lk J := by
  obtain ⟨j1, hf1, hle, hno⟩ := loopIdx_at hp hJ
  rw [hf] at hf1; cases hf1
  suffices ∀ d, j0 + d ≤ J → lk j0 = lk (j0 + d) by simpa [Nat.add_sub_cancel' hle] using this (J - j0) (by omega)
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [ih (by omega), lk_steady (j0 + d) (by omega) (hno _ (by omega) (by omega))]
    rfl

/-- **`Classified.ev` at the spin's load of the generation** (W 63) on `x64Cls`. -/
theorem ev_load63 {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
    {P : Gen.Site} (hp : Placed wCode k) (hgen : P.gen = L.p) (hnw : NoWrap L.p poolBytes)
    {tb : BitVec 64} {g g' : G} {s l : MachineState} {m : DataMem} {es : List Ent}
    (hpc : s.pc = Host.addrOf (k + 63)) (hnl : ¬ lib s.pc)
    (hph : (x64Cls L k m0 Rx O).ph s = some .idle) (hsm : Gen.SmAg x64Rd (x64Cls L k m0 Rx O) tb m s)
    (hmap : Mapped m (L.p + BitVec.ofNat 64 0) 8)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64Cls L k m0 Rx O) P .idle s m l es := by
  have hlen : (63 : Nat) < wCode.length := by decide +kernel
  obtain ⟨hph63, hrem63, hwk63⟩ := ph_at (Rx := Rx) (O := O) (m0 := m0) (L := L) hp hlen hpc
  have hlk63 : lk 63 = .idleR := by decide
  have hthS := hsm.1 (by rw [hph]; simp)
  rw [hph63, hlk63] at hph
  obtain ⟨hok, hcnt, hfr⟩ := facts_of_loopPh ⟨by decide, by decide, by decide⟩ hph
  replace hcnt : CntIn L 1 cntCap s := hcnt
  replace hfr : FrR s := hfr
  -- the state is thread `tb`'s at its loop place
  have hth : LoopTh L tb s := by
    obtain ⟨j0, hf, -, -⟩ := loopIdx_at hp hlen
    have hlj := lk_first hp hlen hf
    exact hthS.1 j0 (by rw [hpc]; exact hf) (by rw [hlj, hlk63]; decide) (by rw [hlj, hlk63]; decide)
  -- the load: R12 the generation of the view, nothing written
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + 63)⟩ := by simp [view, hpc]
  have hld := Pool.gen63 (m := { s.data with dmem := m }) hp (p := L.p) hok.1 hnw hmap
  have hnw' := Pool.word_nowr (m := { s.data with dmem := m }) hp (by decide) (by decide) Pool.ok63R hok.1 hnw hmap
  have hst := stepS_of_step1Acc (DrainWalk.allAcc_and hld hnw')
  obtain ⟨hpc', hdm, -, hr12, hr⟩ : l.pc = Host.addrOf (k + 63 + 1) ∧ l.data.dmem = m ∧ l.data.df = s.data.df ∧
      reg l.data .r12 = BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg l.data r = reg s.data r := by
    refine hmv.2 (fun _ x ↦ x.1.pc = Host.addrOf (k + 63 + 1) ∧ x.1.data.dmem = m ∧ x.1.data.df = s.data.df ∧
      reg x.1.data .r12 = BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 0) 8) ∧
      ∀ r, r ≠ .r12 → reg x.1.data r = reg s.data r) (.inr ⟨hnl, ?_⟩)
    change stepS Host.exe (view s m) _
    rw [hv]
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1.1) hst
  have hent : ∀ e ∈ es, ∀ x ∈ e.bytes, ¬ P.Trk x.1 := quiet_moves hnl (by
    rw [hv]
    exact stepS.mono (fun st _ ws h ↦ ⟨fun sp hs a ha _ ↦ (h.2 sp hs a (mem_addrs ha).1 (mem_addrs ha).2).2,
      fun a _ ↦ by rw [h.1.1.2.1]⟩) hst) hmv
  -- the place after it
  have hlen' : (64 : Nat) < wCode.length := by decide +kernel
  obtain ⟨hph64, hrem64, hwk64⟩ := ph_at (Rx := Rx) (O := O) (m0 := m0) (L := L) hp hlen' hpc'
  have hlk64 : lk 64 = .idleGR := by decide
  have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
    rw [hdm]; exact hsm.2 q hq
  have hokl : LoopOk L m0 l := loopOk_of hok hth (hr .r14 (by decide)) (hr .r15 (by decide))
    (hr .rbx (by decide)) (hr .rbp (by decide)) (hr .rsp (by decide)) hag
  have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp (by decide)) hag
  have hfrl : FrR l := frR_of hfr hth (hr .r13 (by decide)) (hr .rsp (by decide)) hag
  have hwd : Gen.wd (x64Rd.byte m) P.gen = wordOf m (L.p + BitVec.ofNat 64 0) 8 := by
    have h0 : L.p + BitVec.ofNat 64 0 = L.p := by simp
    rw [hgen, h0]; exact wdN_wordOf m L.p 8
  have hlt : wordOf m (L.p + BitVec.ofNat 64 0) 8 < 2 ^ 64 := (wordOf_lt_pow m _ 8).trans_eq (by norm_num)
  have h13 : reg l.data .r13 = reg s.data .r13 := hr .r13 (by decide)
  refine ⟨by rw [hwk64, hwk63], fun e he x ⟨y, hy, hyx⟩ ↦ hyx ▸ hent e he y hy, ?_⟩
  rw [hph64, hlk64, hrem64, hlk64, hrem63, hlk63, hwd,
    loopPh_of (k := .idleGR) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, fun _ ↦ hfrl⟩]
  simp only [phOf, loopRem, h13, hr12]
  by_cases heq : BitVec.ofNat 64 (wordOf m (L.p + BitVec.ofNat 64 0) 8) = reg s.data .r13
  · simp only [heq, ↓reduceIte, true_and]
    exact .inl trivial
  · simp only [heq, ↓reduceIte]
    refine .inr ⟨trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], fun h ↦ heq ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h

/-- **`Classified.ev` at the join** (W 201, `lock cmpxchgq %rcx, 256(%r14)`) on `x64Cls`, at `gated`: a locked step
on memory. Where the entry word held RAX (not closed, `PlaceFact`) it now holds RCX = RAX + 1 and the worker is at
`take` (ZF); else memory is as it was and the worker stays `gated`. Named premises besides `ev_load63`'s: the entry
word is off the thread's private bytes (`hpe`, the layout's). -/
theorem ev_join201 {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}
    {P : Gen.Site} (hp : Placed wCode k) (hent : P.ent = Pool.entryAt L.p) (hnw : NoWrap L.p poolBytes)
    {tb : BitVec 64} {g g' : G} {s l : MachineState} {m : DataMem} {es : List Ent}
    (hpc : s.pc = Host.addrOf (k + 201)) (hnl : ¬ lib s.pc)
    (hph : (x64Cls L k m0 Rx O).ph s = some .gated) (hsm : Gen.SmAg x64Rd (x64Cls L k m0 Rx O) tb m s)
    (hmap : Mapped m (Pool.entryAt L.p) 8) (hpe : ∀ q, InRange (Pool.entryAt L.p) 8 q → ¬ x64Pv L tb q)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64Cls L k m0 Rx O) P .gated s m l es := by
  have hlen : (201 : Nat) < wCode.length := by decide +kernel
  obtain ⟨hph1, hrem1, hwk1⟩ := ph_at (Rx := Rx) (O := O) (m0 := m0) (L := L) hp hlen hpc
  have hlk1 : lk 201 = .gatedJ := by decide
  have hthS := hsm.1 (by rw [hph]; simp)
  rw [hph1, hlk1] at hph
  obtain ⟨hok, hcnt, hrax, hrcx⟩ := facts_of_loopPh ⟨by decide, by decide, by decide⟩ hph
  replace hcnt : CntIn L 1 cntCap s := hcnt
  have hth : LoopTh L tb s := by
    obtain ⟨j0, hf, -, -⟩ := loopIdx_at hp hlen
    have hlj := lk_first hp hlen hf
    exact hthS.1 j0 (by rw [hpc]; exact hf) (by rw [hlj, hlk1]; decide) (by rw [hlj, hlk1]; decide)
  obtain ⟨hl, hd⟩ := List.getElem?_eq_some_iff.1 Pool.joinD_at
  have hj : Host.prog[k + 201]? = some Pool.joinD := hd ▸ List.isInfixAt_iff_getElem?.1 hp.1 201 hl
  have hdir : (arch lib Call Spawn).direct s := .inl (Pool.flushAt_lock hj hpc)
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + 201)⟩ := by simp [view, hpc]
  have hst := stepS_of_step1Acc (Pool.join201 (m := { s.data with dmem := m }) hp (p := L.p) hok.1 hnw hmap)
  have hpost := hmv.2 (fun _ x ↦ x.1.pc = Host.addrOf (k + 201 + 1) ∧ x.1.data.df = s.data.df ∧
      ((wordOf m (Pool.entryAt L.p) 8 = (reg s.data .rax).toNat ∧ x.1.data.status.zf = true ∧
          (∀ r, reg x.1.data r = reg s.data r) ∧ SameOutside m x.1.data.dmem (InRange (Pool.entryAt L.p) 8) ∧
          WordAt x.1.data.dmem (Pool.entryAt L.p) 8 (reg s.data .rcx).toNat) ∨
        (wordOf m (Pool.entryAt L.p) 8 ≠ (reg s.data .rax).toNat ∧ x.1.data.status.zf = false ∧
          x.1.data.dmem = m ∧ reg x.1.data .rax = BitVec.ofNat 64 (wordOf m (Pool.entryAt L.p) 8) ∧
          ∀ r, r ≠ .rax → reg x.1.data r = reg s.data r))) (.inr ⟨hnl, by
    change stepS Host.exe (view s m) _
    rw [hv]
    exact stepS.mono (fun st _ _ h _ _ ↦ h.1) hst⟩)
  obtain ⟨hpc', -, hcase⟩ := hpost
  replace hpc' : l.pc = Host.addrOf (k + 202) := hpc'
  have hvw : (arch lib Call Spawn).view m es = l.data.dmem := moves_view hmv
  have hlen' : (202 : Nat) < wCode.length := by decide +kernel
  obtain ⟨hph2, hrem2, hwk2⟩ := ph_at (Rx := Rx) (O := O) (m0 := m0) (L := L) hp hlen' hpc'
  have hlk2 : lk 202 = .gatedT := by decide
  simp only [Gen.Ev, Gen.Keep]
  rw [hph2, hlk2, hrem2, hlk2, hrem1, hlk1]
  have hwdE : ∀ d : DataMem, Gen.wd (fun q ↦ d.get? q) P.ent = wordOf d (Pool.entryAt L.p) 8 := fun d ↦ by
    rw [hent]; exact wdN_wordOf d _ 8
  rcases hcase with ⟨hw, hz, hr, hso, hwl⟩ | ⟨-, hz, hdm, -, hr⟩
  · -- the join: the entry word one more, at `take`
    have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
      rw [hso q fun h ↦ hpe q h hq]; exact hsm.2 q hq
    have hokl : LoopOk L m0 l := loopOk_of hok hth (hr _) (hr _) (hr _) (hr _) (hr .rsp) hag
    have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp) hag
    refine ⟨⟨by simp only [loopRem, hr], by rw [hwk2, hwk1]⟩, .inr ⟨?_, hdir, ?_, fun x _ hx ↦ ?_, ?_⟩⟩
    · rw [loopPh_of (k := .gatedT) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, trivial⟩]; simp [phOf]; exact hz
    · change ¬ Gen.Closed (Gen.wd (fun q ↦ m.get? q) P.ent)
      rw [hwdE, hw]; exact Nat.not_le.mpr hrax
    · show ((arch lib Call Spawn).view m es).get? x = m.get? x
      rw [hvw]; exact hso x (by rw [hent] at hx; exact hx)
    · change Gen.wd (fun q ↦ ((arch lib Call Spawn).view m es).get? q) P.ent = _
      rw [hvw, hwdE, show Gen.wd (x64Rd.byte m) P.ent = _ from hwdE m, hwl.2, hw, hrcx, BitVec.toNat_add]
      have : (reg s.data .rax).toNat + 1 < 2 ^ 64 := by unfold Gen.closedBit at hrax; omega
      simp only [BitVec.toNat_ofNat]
      rw [Nat.one_mod_eq_one.mpr (by norm_num), Nat.mod_eq_of_lt this]
  · -- a failed join: memory as it was, still `gated`
    have hag : ∀ q, x64Pv L tb q → l.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ by
      rw [hdm]; exact hsm.2 q hq
    have hokl : LoopOk L m0 l := loopOk_of hok hth (hr _ (by decide)) (hr _ (by decide)) (hr _ (by decide))
      (hr _ (by decide)) (hr .rsp (by decide)) hag
    have hcntl : CntIn L 1 cntCap l := cntIn_of hcnt hth (hr .rsp (by decide)) hag
    refine ⟨⟨by simp only [loopRem, hr .r12 (by decide)], by rw [hwk2, hwk1]⟩, .inl ⟨.inl ?_, .inr ⟨hdir, ?_⟩⟩⟩
    · rw [loopPh_of (k := .gatedT) ⟨by decide, by decide, by decide⟩ ⟨hokl, hcntl, trivial⟩]; simp [phOf]; exact hz
    · intro x _; show ((arch lib Call Spawn).view m es).get? x = m.get? x; rw [hvw, hdm]

end

end ProverAsm.Threads.Inv
