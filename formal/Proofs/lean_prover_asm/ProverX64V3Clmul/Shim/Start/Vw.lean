module

public import ProverX64V3Clmul.Shim.Start.Calls
public import ProverX64V3Clmul.Shim.Start.Step

/-!
# `start`'s calls of `vec_with`

`leaq 16(%rsp), %rdi; movq n, %rsi; callq vec_with::<T>` at a cut of `start` (`vw_call`): the
callee's `VwSpecAl` at the frame's `16(%rsp)` (offset `24`), its return at a cut `B` with the base
regions; `B`'s facts from the result (`VwOut`), `SBase` with the new block owned, the frame's other
bytes and the blocks `start` owned as before.

`obj_frame`: the frame's bytes as a callee's object (`FPre`).
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Ctx FreshB)
open ProverX64V3Clmul.Shim.Callees.VecWith (VwSpecAl)

@[expose] public section

/-- **`vec_with`'s result** at `out` for the count `n`, the blocks `new` it handed out:
`ALLOC_FAILED` (the capacity word all ones, the status `4` at byte `8`), or the `Vec` of capacity
`n` and length `0`, its pointer the dangling `al` for `n = 0`, else a new block of `size · n`
bytes. -/
def VwOut (al size : Nat) (n : BitVec 64) (d : DataMem) (out : BitVec 64) (new : List HeapBlock) :
    Prop :=
  (word d out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt d (out + 8#64) [4, 0, 0, 0] ∧ new = []) ∨
    (word d out = n ∧ word d (out + 16#64) = 0#64 ∧
      ((n.toNat = 0 ∧ word d (out + 8#64) = BitVec.ofNat 64 al ∧ new = []) ∨
        (n.toNat ≠ 0 ∧ word d (out + 8#64) ≠ 0 ∧ (word d (out + 8#64)).toNat % al = 0 ∧
          size * n.toNat + al ≤ 2 ^ 63 ∧ new = [(word d (out + 8#64), size * n.toNat)])))

/-- **`vec_with`'s postcondition with the live blocks kept on `ALLOC_FAILED`**: `VwPostAl`, the
runtime's live blocks unchanged on failure (requested of `VwPostAl` and `finish_grow`'s `FgPost`;
until then `vw_call` takes the contract in this form), the hole left alone (`HoleKept`, decision
11). -/
def VwPostL [Kraken.Labels] (al size : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let n := (reg m .rsi).toNat; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ', RtPost rt S σ σ' (InRange out 24) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone) ∧
    ((word m'.dmem out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt m'.dmem (out + 8#64) [4, 0, 0, 0] ∧
        σ'.live = σ.live) ∨
      (word m'.dmem out = reg m .rsi ∧ word m'.dmem (out + 16#64) = 0#64 ∧
        ((n = 0 ∧ q = BitVec.ofNat 64 al ∧ σ'.live = σ.live) ∨
          (n ≠ 0 ∧ q ≠ 0 ∧ q.toNat % al = 0 ∧ size * n + al ≤ 2 ^ 63 ∧
            Handed S σ σ' (fun _ ↦ False) m m' q (size * n) ∧ σ'.live = (q, size * n) :: σ.live))))

/-- `vec_with::<T>`'s contract in the form `vw_call` takes. -/
def VwSpecL [Host] (sym : Label) (al size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (Callees.VecWith.VwPre rt S σ) (VwPostL al size rt S σ)

section
variable [Host] {c : SC}

/-- A range of the frame's is in the frame. -/
theorem inFrame_of (h : SHyp c) {o n : Nat} (hn0 : 0 < n) (hon : o + n ≤ fsz + 8) {a : BitVec 64}
    (ha : InRange (c.base + BitVec.ofNat 64 o) n a) : InFrame c a := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hnw : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hx : (c.base + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by omega
  rw [inRange_iff hx, hnw] at ha
  show InRange c.base (fsz + 8) a
  rw [inRange_iff (by omega)]
  omega

/-- **The frame's bytes from `o` as a callee's object** (`FPre`'s): data memory, not wrapping, apart
from the call's stack, none of the runtime's, no GOT slot's. -/
theorem obj_frame (h : SHyp c) {σ : RtState} {d : MachineData} (hn : RtNow c.rc σ d.dmem)
    (hk : Kept c.m0.dmem d.dmem) (hrsp : rspOf d = c.base) {o n : Nat} (ho : 8 ≤ o) (hn0 : 0 < n)
    (hon : o + n ≤ fsz + 8) :
    Mapped d.dmem (c.base + BitVec.ofNat 64 o) n ∧ NoWrap (c.base + BitVec.ofNat 64 o) n ∧
      Apart (c.base + BitVec.ofNat 64 o) n (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) ∧
      (∀ i < n, ¬ σ.own (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      GotApart (c.base + BitVec.ofNat 64 o) n := by
  have := h.rsp
  have hb := SC.base_toNat h
  obtain ⟨hm, hnw, hno⟩ := callerObj_frame h hn hk hrsp ho hn0 hon _ (List.mem_singleton_self _)
  refine ⟨hm, hnw, ?_, fun i hi ↦ (hno i hi).1, fun l hl i hi hin ↦ ?_⟩
  · unfold Apart
    rw [hrsp, toNat_add_ofNat _ _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact h.rtpre.2.2.2.2.2 l hl i hi (frame_scratch h (inFrame_of h hn0 hon hin))

/-- `vec_with`'s post, as the blocks it handed out. -/
theorem vw_new {al size : Nat} (hsz : 0 < size) {σ σ' : RtState} {m m' : MachineData}
    {out n : BitVec 64}
    (hres : (word m'.dmem out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧
        BytesAt m'.dmem (out + 8#64) [4, 0, 0, 0] ∧ σ'.live = σ.live) ∨
      (word m'.dmem out = n ∧ word m'.dmem (out + 16#64) = 0#64 ∧
        ((n.toNat = 0 ∧ word m'.dmem (out + 8#64) = BitVec.ofNat 64 al ∧ σ'.live = σ.live) ∨
          (n.toNat ≠ 0 ∧ word m'.dmem (out + 8#64) ≠ 0 ∧ (word m'.dmem (out + 8#64)).toNat % al = 0 ∧
            size * n.toNat + al ≤ 2 ^ 63 ∧
            Handed c.S σ σ' (fun _ ↦ False) m m' (word m'.dmem (out + 8#64)) (size * n.toNat) ∧
            σ'.live = (word m'.dmem (out + 8#64), size * n.toNat) :: σ.live)))) :
    ∃ new : List HeapBlock, σ'.live = new ++ σ.live ∧ new.Nodup ∧
      (∀ b ∈ new, 0 < b.2 ∧ ∀ i < b.2,
        σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) ∧
      VwOut al size n m'.dmem out new := by
  rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5, h6, h7, h8⟩⟩
  · exact ⟨[], h3, List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim, .inl ⟨h1, h2, rfl⟩⟩
  · exact ⟨[], h5, List.nodup_nil, fun _ hb ↦ (List.not_mem_nil hb).elim,
      .inr ⟨h1, h2, .inl ⟨h3, h4, rfl⟩⟩⟩
  · refine ⟨[_], h8, List.nodup_singleton _, fun b hb ↦ ?_, .inr ⟨h1, h2, .inr ⟨h3, h4, h5, h6, rfl⟩⟩⟩
    rw [List.mem_singleton] at hb
    subst hb
    refine ⟨Nat.mul_pos hsz (Nat.pos_of_ne_zero h3), fun i hi ↦ ?_⟩
    rcases (h7.2.2 i hi).1 with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact h'.elim

/-- **A call of `vec_with::<T>`** (`T` of `size` bytes, aligned to `al`) at its contract, with
`out` the frame's `16(%rsp)`: its return at `B` with the base regions, `B`'s facts from the result,
`SBase` with the new block, the frame's bytes past `out` and the leaf's writes, and the blocks
`start` owned, as at `A`. -/
theorem vw_call (h : SHyp c) {sym : Label} {al size : Nat} (hsz : 0 < size)
    (hspec : VwSpecL sym al size c.rt c.S) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) (hA0 : A.rs[0]? = some (17, fsz + 8))
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo : List HeapBlock} (hb : SBase c todo s.data)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call sym i)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp0 : S.reg .rsp = some (.ptr 0 (0 : Nat))) (hrdi0 : S.reg .rdi = some (.ptr 0 (24 : Nat)))
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B 6 S lim [(0, 24, 48)] [] = true) (hB6 : B.rs.length ≤ 6)
    (hBal : B.aliases = []) (hBbd : B.bounds = [])
    (hcv : (A.dirty ++ lim ++ [(0, 24, 48)]).all (covered σs (exOf res resM) A B) = true)
    (hP : ∀ (d2 : MachineData) (new : List HeapBlock), SBase c (todo ++ new) d2 →
      (∀ a, InFrame c a → ¬ InRange (c.base + BitVec.ofNat 64 24) 24 a →
        ¬ InLim (A.envAt c.k g s.data) lim a → d2.dmem.get? a = s.data.dmem.get? a) →
      (∀ b ∈ todo, ∀ j < b.2,
        d2.dmem.get? (b.1 + BitVec.ofNat 64 j) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 j)) →
      (∀ a, c.Held a → ¬ InFrame c a → ¬ InLim (A.envAt c.k g s.data) lim a →
        d2.dmem.get? a = s.data.dmem.get? a) →
      VwOut al size (reg s1.data .rsi) d2.dmem (c.base + BitVec.ofNat 64 24) new →
      P' (gC σs res resM (A.envAt c.k g s.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gC σs res resM (A.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw hlim hb
  obtain ⟨hdf1, ⟨σ, hn, ht, hlv⟩, hin, hhole1, hag1⟩ := hb1
  have hrsp : rspOf s1.data = c.base := by
    have := leaf_ptr0 hA0 hA.fixed hm hrsp0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 24 := leaf_ptr0 hA0 hA.fixed hm hrdi0
  have hfr0 : (A.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 hA0 hA.fixed s.data _
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  -- The leaf's writes are held bytes, so not the blocks `start` owns.
  have hlimT : ∀ b ∈ todo, ∀ j < b.2,
      ¬ InLim (A.envAt c.k g s.data) lim (b.1 + BitVec.ofNat 64 j) := fun b hbm j hj hl ↦
    (writable_lim h h.got hrs hA.fixed hlim hl).1.not_fresh ((ht.2 b hbm).2.1 j hj)
  refine call_step h hrs hlab hA hheld hm hpc (todo := todo) hn hk1 hrsp (hspec σ)
    ⟨hdf1, rtpre_of h hn hk1 hrsp, fun o ho ↦ ?_, List.pairwise_singleton _ _⟩ hi
    (G := fun _ ↦ False) (fun _ h ↦ h.elim) hok hB6 hBal hBbd hcv fun s2 hq ↦ ?_
  · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho
    rw [hrdi]
    exact obj_frame h hn hk1 hrsp (o := 24) (n := 24) (by decide) (by decide) (by decide)
  obtain ⟨hdf2, hhole2, σ', hpost, hown, hres⟩ := hq
  have hWF : ∀ a, InRange (reg s1.data .rdi) 24 a → InFrame c a := fun a ha ↦
    inFrame_of h (o := 24) (n := 24) (by decide) (by decide) (by rw [← hrdi]; exact ha)
  obtain ⟨new, hlive, hnd, hnew, hout⟩ := vw_new (c := c) (σ := σ) hsz hres
  have hW : ∀ a, InRange (reg s1.data .rdi) 24 a → InFrame c a ∨ False := fun a ha ↦ .inl (hWF a ha)
  refine ⟨σ', InRange (reg s1.data .rdi) 24, hpost, fun a ha ↦ .inl ⟨(0, 24, 48),
    List.mem_singleton_self _, c.base, fsz + 8, hfr0, ?_⟩, hown, fun b hbm ↦ ⟨?_, fun j hj hwj ↦ ?_⟩,
    fun _ _ _ ↦ ?_⟩
  · have hx : (c.base + BitVec.ofNat 64 24).toNat = c.base.toNat + 24 := toNat_add_ofNat _ _ (by omega)
    rw [hrdi, inRange_iff (by omega), hx] at ha
    exact ⟨by simp only; omega, by simp only; omega⟩
  · rw [hlive]; exact List.mem_append_right _ (ht.2 b hbm).1
  · exact (held_inFrame h (hWF _ hwj)).not_fresh ((ht.2 b hbm).2.1 j hj)
  have hbase := base_call h hn ht hlv hin hk1 hrsp hpost hdf2 hW (fun _ h ↦ h.elim) hown hlive hnd hnew
    (hhole1.trans hhole2) hag1
  refine hP s2.data new hbase (fun a ha hno hnl ↦ ?_) (fun b hbm j hj ↦ ?_)
    (fun a ha hnf hnl ↦ ?_) (by rw [← hrdi]; exact hout)
  · rw [call_frame h hn hk1 hrsp hpost ha (by rw [hrdi]; exact hno)]
    exact hsame a hnl
  · rw [call_block h hn ht hrsp hpost hW hbm (fun _ _ h ↦ h) j hj]
    exact hsame _ (hlimT b hbm j hj)
  · rw [call_keep hn hk1 hrsp hpost ha.not_fresh ha.2.2.1 fun hw ↦ hnf (hWF a hw)]
    exact hsame a hnl

end

end

end ProverX64V3Clmul.Shim.Start
