module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.Effect
public import ProverAsm.Runtime.X64.Topology.Value
public import Elf.X64.Sym.Cfg.At

/-!
# A function that calls nothing of the runtime's

`std::path`'s functions touch only memory that their caller gives them and their own stack: they call neither the C
library nor the allocator. `MemEff S G m m'` is the effect of such a call, with no runtime in it: the callee-saved
registers kept, memory changed only on its stack and in `G`. `MemEff.eff` makes it an `Eff` that leaves the runtime's
state as it is, so the runtime appears only in the contracts for the other directories.

A function with a frame of `f` bytes (the bytes below its entry's RSP, down to where RSP stays in the body):

- `Fn`: what holds from its entry `m0` on: its stack, where it saves the caller's registers (`rs`: offset in the
  frame, register), its locals below `lo`, the bytes `G` it writes for its caller.
- `In`: the state between two walks: the saved registers in the frame, the callee-saved registers `kp` it never uses.
- `In.walk`: a walk from such a state; `In.call`: a callee's return; `In.done`: its own return.
-/

namespace ProverAsm.Runtime.Topo.PathBack

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The byte at `a`, as a number. -/
def bt (d : DataMem) (a : BitVec 64) : Nat := ((d.get? a).getD 0).toNat

/-- The `n` bytes at `a` are data memory that does not wrap around, off the call's stack. -/
def Off (S : Nat) (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ ∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)

/-- **The effect of a call that uses no runtime**: `G` the bytes it writes for its caller. -/
structure MemEff (S : Nat) (G : BitVec 64 → Prop) (m m' : MachineData) : Prop where
  saved : Saved m m'
  df : m'.df = false
  same : SameOutside m.dmem m'.dmem fun p ↦ scratch m S p ∨ G p

/-- The frame's base. -/
abbrev fr (f : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 f

/-- **What holds of a function from its entry on.** -/
structure Fn (S f lo : Nat) (G : BitVec 64 → Prop) (rs : List (Nat × Reg64)) (m0 : MachineData) : Prop where
  stk : StackOk m0 S
  le : f ≤ S
  lo_le : lo ≤ f
  off : ∀ q ∈ rs, lo ≤ q.1 ∧ q.1 + 8 ≤ f
  out : ∀ p, G p → ¬ scratchRet m0 S p

/-- **A state of the function's body.** -/
structure In (S f : Nat) (G : BitVec 64 → Prop) (rs : List (Nat × Reg64)) (kp : List Reg64) (m0 m : MachineData) :
    Prop where
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem fun p ↦ scratch m0 S p ∨ G p
  ret : WordAt m.dmem (rspOf m0) 8 (retOf m0).toBitVec.toNat
  saved : ∀ q ∈ rs, WordAt m.dmem (fr f m0 + BitVec.ofNat 64 q.1) 8 (reg m0 q.2).toNat
  keep : ∀ r ∈ kp, reg m r = reg m0 r
  df : m.df = false

/-- The stack below the frame and the frame's first `lo` bytes. -/
def Low (S f lo : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - f + lo

/-- The regions of a walk: the frame with the return address, the bytes it writes, the bytes it reads. -/
abbrev regsOf (f : Nat) (m0 : MachineData) (Os Rs : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (fr f m0, f + 8) :: (Os ++ Rs)

/-- A walk's environment. -/
def envOf (f : Nat) (m0 m : MachineData) (ret : BitVec 64) (Os Rs : List (BitVec 64 × Nat)) : Env :=
  { Env.ofMachine m (regsOf f m0 Os Rs) (fun _ ↦ 0) ret with roRegions := List.range' (1 + Os.length) Rs.length }

/-- What a proof reads of a walk's environment. -/
structure EnvOf (E : Env) (m : MachineData) (regs : List (BitVec 64 × Nat)) : Prop where
  rg : E.regions = regs
  mem : E.mem0 = m.dmem
  reg : ∀ r, E.regs r = m.regs.get64 r
  wf : E.WFRo

/-- A walk's first state. -/
def cutS (sizes ro : List Nat) (regs : List (Reg64 × Sym)) (als : List (Sym × Nat × Int) := [])
    (kn : List Write := []) : SState :=
  { init sizes regs [] [] als with known := kn, roRegions := ro }

/-- A leaf's calls return to directive `j`, it writes in `lim`, and it leaves the registers `kp`. -/
def leafOk (j : Nat) (lim : List (Nat × Nat × Nat)) (kp : List Reg64) (lf : Leaf) : Bool :=
  (match lf.stop with
    | .call _ i => i == j
    | .callAt _ i => i == j
    | _ => true) && writesWithin lf.S lim && kp.all fun r ↦ lf.S.reg r == some (.reg r)

/-- The entry's walk saved the registers `rs`. -/
def savesOk (L : SState) (rs : List (Nat × Reg64)) : Bool :=
  rs.all fun q ↦ (List.range 8).all fun i ↦ findWrite 0 (q.1 + i) L.mem == some (.reg q.2, i)

/-- A return: RSP past the return address, the registers `rs` popped, `kp` as they were, no other callee-saved. -/
def exitChk (L : SState) (f : Nat) (rs : List (Nat × Reg64)) (kp : List Reg64) : Bool :=
  L.reg .rsp == some (.ptr 0 ((f + 8 : Nat) : Int)) && rs.all (fun q ↦ L.reg q.2 == some (.load 0 q.1 8)) &&
    kp.all (fun r ↦ L.reg r == some (.reg r)) &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ rs.any (·.2 == r) || kp.any (· == r)

end

public section

section
variable {S S' f lo : Nat} {G G' V : BitVec 64 → Prop} {rs : List (Nat × Reg64)} {kp : List Reg64}
  {m0 m m1 m2 : MachineData} {a p : BitVec 64} {n o : Nat}

/-! ## The effect -/

theorem scr_ret (h : StackOk m S) (hp : scratch m S p) : scratchRet m S p := by
  have h1 := h.1
  have h2 := h.2.1
  rw [scratch_iff h1] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **The runtime's side of such a call**: its state unchanged. -/
theorem MemEff.eff [Kraken.Labels] {rt : Runtime} {σ : RtState} (h0 : CallOk rt S σ [] m) (h : MemEff S G m m1)
    (hG : ∀ p, G p → (m.dmem.get? p).isSome ∧ ¬ σ.own p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ G (gotAddr l + BitVec.ofNat 64 i)) : Eff rt S σ σ G [] [] m m1 := by
  obtain ⟨⟨hpre, -, -⟩, -, -⟩ := h0
  have hl : σ.live.Perm ([] ++ σ.live) := .refl _
  have hW : WrOk σ [] m (fun p ↦ scratch m S p ∨ G p) :=
    ⟨fun p hp ↦ hp.elim (fun hs ↦ ⟨stackOk_mapped hpre.1 (scr_ret hpre.1 hs), zone_off_stack hpre
        (fun _ h ↦ absurd h not_inBlks_nil) (scr_ret hpre.1 hs)⟩) fun hs ↦ ⟨(hG p hs).1, HashSet.zone_nil (hG p hs).1 (hG p hs).2⟩,
      fun l hl i hi hp ↦ hp.elim (fun hs ↦ hpre.2.2.2.2.2 l hl i hi (scr_ret hpre.1 hs)) (hg l hl i hi)⟩
  exact ((Body.start hpre hl).write hW h.saved.2 h.same fun _ h ↦ .inl h).eff hl (.refl _) (fun _ h ↦ h) h.saved.1 h.df

theorem out_mono {d d' : DataMem} (h : SameOutside d d' V) (hV : ∀ p, V p → G p) : SameOutside d d' G :=
  fun p hp ↦ h p fun h1 ↦ hp (hV p h1)

/-- An effect with more bytes written. -/
theorem MemEff.mono (h : MemEff S G m m1) (hG : ∀ p, G p → G' p) : MemEff S G' m m1 :=
  ⟨h.saved, h.df, out_mono h.same fun p hp ↦ hp.imp id (hG p)⟩

/-! ## The frame -/

theorem Fn.fr_toNat (F : Fn S f lo G rs m0) : (fr f m0).toNat = (rspOf m0).toNat - f :=
  toNat_sub_of_le (Nat.le_trans F.le F.stk.1)

/-- An address in the frame. -/
theorem Fn.at_ (F : Fn S f lo G rs m0) (ho : o < f + 8) :
    (fr f m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - f + o := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.le
  rw [toNat_add_of_lt (by rw [F.fr_toNat]; omega), F.fr_toNat]

/-- The frame's top is the entry's RSP. -/
theorem fr_top : fr f m0 + BitVec.ofNat 64 f = rspOf m0 := BitVec.sub_add_cancel _ _

theorem Fn.low_scr (F : Fn S f lo G rs m0) (h : Low S f lo m0 p) : scratch m0 S p := by
  have h1 := F.stk.1
  have h3 := F.le
  have h4 := F.lo_le
  unfold Low at h
  rw [scratch_iff h1]
  omega

/-- The function after its entry's walk: the locals below `lo`, the registers `rs` saved. -/
theorem Fn.re (F : Fn S f f G [] m0) (hlo : lo ≤ f) (hoff : ∀ q ∈ rs, lo ≤ q.1 ∧ q.1 + 8 ≤ f) :
    Fn S f lo G rs m0 := ⟨F.stk, F.le, hlo, hoff, F.out⟩

/-! ## The state -/

/-- The entry. -/
theorem In.start (F : Fn S f lo G [] m0) (hd : m0.df = false) : In S f G [] kp m0 m0 := by
  refine ⟨fun _ h ↦ h, fun _ _ ↦ rfl, wordAt_ret fun i hi ↦ stackOk_mapped F.stk ?_, fun _ h ↦ (nomatch h),
    fun _ _ ↦ rfl, hd⟩
  have h2 := F.stk.2.1
  rw [scratchRet_iff F.stk.1 h2, toNat_add_of_lt (by omega)]
  omega

theorem In.save (h : In S f G [] kp m0 m)
    (hs : ∀ q ∈ rs, WordAt m.dmem (fr f m0 + BitVec.ofNat 64 q.1) 8 (reg m0 q.2).toNat) : In S f G rs kp m0 m :=
  ⟨h.kept, h.same, h.ret, hs, h.keep, h.df⟩

/-- **A stretch** that writes the locals, the stack below the frame and `G`. -/
theorem In.step (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem V) (hV : ∀ p, V p → Low S f lo m0 p ∨ G p)
    (hr : ∀ r ∈ kp, reg m1 r = reg m r) (hd : m1.df = false) : In S f G rs kp m0 m1 := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.le
  have hw : ∀ (a : BitVec 64) (v : Nat), (rspOf m0).toNat - f + lo ≤ a.toNat →
      a.toNat + 8 ≤ (rspOf m0).toNat + 8 → WordAt m.dmem a 8 v → WordAt m1.dmem a 8 v := fun a v h4 h5 hw ↦
    hw.of_agree fun i hi ↦ hs _ fun hv ↦ by
      have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_of_lt (by omega)
      rcases hV _ hv with h6 | h6
      · unfold Low at h6
        rw [e] at h6
        omega
      · refine F.out _ h6 ?_
        rw [scratchRet_iff h1 h2, e]
        omega
  refine ⟨fun p hp ↦ hk p (h.kept p hp), fun p hp ↦ ?_, ?_, fun q hq ↦ ?_, fun r hm ↦ (hr r hm).trans (h.keep r hm),
    hd⟩
  · exact (hs p fun hv ↦ hp ((hV p hv).imp F.low_scr id)).trans (h.same p hp)
  · have h4 := F.lo_le
    exact hw _ _ (by omega) (Nat.le_refl _) h.ret
  · obtain ⟨h4, h5⟩ := F.off q hq
    refine hw _ _ ?_ ?_ (h.saved q hq) <;> rw [F.at_ (by omega)] <;> omega

/-- A state of a function that writes more. -/
theorem In.mono (h : In S f G rs kp m0 m) (hG : ∀ p, G p → G' p) : In S f G' rs kp m0 m :=
  ⟨h.kept, out_mono h.same fun p hp ↦ hp.imp id (hG p), h.ret, h.saved, h.keep, h.df⟩

/-- A byte of the caller's that the function does not write. -/
theorem In.get (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) (ho : Off S m0 a n) {i : Nat} (hi : i < n)
    (hG : ¬ G (a + BitVec.ofNat 64 i)) : m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  h.same _ fun hp ↦ hp.elim (fun hs ↦ ho.2.2 i hi (scr_ret F.stk hs)) hG

/-- A word of the caller's that the function does not write. -/
theorem In.word (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) (ho : Off S m0 a n)
    (hG : ∀ i < n, ¬ G (a + BitVec.ofNat 64 i)) {v : Nat} (hw : WordAt m0.dmem a n v) : WordAt m.dmem a n v :=
  hw.of_agree fun i hi ↦ h.get F ho hi (hG i hi)

/-- The frame is mapped. -/
theorem In.frame (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) (ho : o + n ≤ f + 8) :
    Mapped m.dmem (fr f m0 + BitVec.ofNat 64 o) n := fun i hi ↦ by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.le
  rw [addr_add]
  refine h.kept _ (stackOk_mapped F.stk ?_)
  rw [scratchRet_iff h1 h2, F.at_ (by omega)]
  omega

/-- **A word of the caller's that a stretch on the stack does not touch.** -/
theorem Off.word {N v : Nat} {d d' : DataMem} (ho : Off S m0 a N) (hs : SameOutside d d' V)
    (hV : ∀ p, V p → scratchRet m0 S p) (hn : o + n ≤ N) (hw : WordAt d (a + BitVec.ofNat 64 o) n v) :
    WordAt d' (a + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hs _ fun hv ↦ by
    rw [addr_add] at hv
    exact ho.2.2 (o + i) (by omega) (hV _ hv)

/-- Part of the caller's bytes. -/
theorem Off.part (h : Off S m a n) {k : Nat} (hk : o + k ≤ n) (h0 : 0 < k) : Off S m (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.shift hk, h.2.1.shift hk h0, fun i hi ↦ by rw [addr_add]; exact h.2.2 _ (by omega)⟩

/-! ## A callee -/

/-- The stack at a call from the body. -/
theorem In.stack (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m1) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S) :
    StackOk m1 S' := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have hn : (rspOf m1).toNat = (rspOf m0).toNat - f := by rw [hr, F.fr_toNat]
  refine ⟨by omega, by omega, fun i hi ↦ h.kept _ (stackOk_mapped F.stk (scratchRet_down F.stk hr hS ?_))⟩
  unfold scratchRet InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The caller's bytes at a call from the body. -/
theorem In.off (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m1) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S)
    (ho : Off S m0 a n) : Off S' m1 a n :=
  ⟨fun i hi ↦ h.kept _ (ho.1 i hi), ho.2.1, fun i hi hs ↦ ho.2.2 i hi (scratchRet_down F.stk hr hS hs)⟩

/-- Bytes of the frame at a call from the body: above the callee's return address. -/
theorem In.frameOff (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m1) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S)
    (h8 : 8 ≤ o) (hn : 0 < n) (ho : o + n ≤ f) : Off S' m1 (fr f m0 + BitVec.ofNat 64 o) n := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.at_ (o := o) (by omega)
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - f := by rw [hr, F.fr_toNat]
  refine ⟨fun i hi ↦ h.kept _ (stackOk_mapped F.stk ?_), ?_, fun i hi hs ↦ ?_⟩
  · rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  · unfold NoWrap
    omega
  · rw [scratchRet_iff (by omega) (by omega), toNat_add_of_lt (by omega)] at hs
    omega

/-- **A callee's return.** -/
theorem In.call (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m1) (hr : rspOf m1 = fr f m0) (hS : f + S' ≤ S)
    (e : MemEff S' G' m1 m2) (hG : ∀ p, G' p → Low S f lo m0 p ∨ G p) (hkp : ∀ r ∈ kp, calleeSaved r = true) :
    In S f G rs kp m0 m2 := by
  refine h.step F e.saved.2 e.same (fun p hp ↦ hp.elim (fun hs ↦ .inl ?_) (hG p))
    (fun r hm ↦ e.saved.1 r (hkp r hm)) e.df
  have h1 := F.stk.1
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - f := by rw [hr, F.fr_toNat]
  rw [scratch_iff (by omega), hr1] at hs
  unfold Low
  omega

/-- **A word that a stretch does not touch.** -/
theorem word_kept {d d' : DataMem} {v : Nat} (hs : SameOutside d d' V) (hn : a.toNat + n ≤ 2 ^ 64)
    (hV : ∀ p, V p → p.toNat < a.toNat ∨ a.toNat + n ≤ p.toNat) (hw : WordAt d a n v) : WordAt d' a n v :=
  hw.of_agree fun i hi ↦ hs _ fun hv ↦ by
    have := hV _ hv
    rw [toNat_add_of_lt (by omega)] at this
    omega

end

/-! ## Walks -/

section
variable {E : Env} {regs : List (BitVec 64 × Nat)} {m : MachineData} {r o n sz v : Nat} {b p : BitVec 64}

theorem EnvOf.at_ (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz)) : E.regions[r]? = some (b, sz) := by
  rw [h.rg]
  exact hr

theorem EnvOf.base (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz)) : E.base r = b := Env.base_eq (h.at_ hr)

/-- A loaded word. -/
theorem EnvOf.load [Kraken.Labels] (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz))
    (hw : WordAt m.dmem (b + BitVec.ofNat 64 o) n v) : (Sym.load r o n).eval E = BitVec.ofNat 64 v :=
  load_word (by rw [h.base hr]) (by rw [h.mem]; exact hw)

/-- A loaded word's number. -/
theorem EnvOf.loadN [Kraken.Labels] (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz))
    (hw : WordAt m.dmem (b + BitVec.ofNat 64 o) n v) (hn : v < 2 ^ 64) : ((Sym.load r o n).eval E).toNat = v := by
  rw [h.load hr hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem wordAt_byte {d : DataMem} {a : BitVec 64} (h : (d.get? a).isSome) : WordAt d a 1 (bt d a) := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [h0]
    exact h
  · unfold wordOf bt
    rw [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, Nat.pow_zero, Nat.mul_one, Nat.add_zero]

/-- One byte is a word of one byte. -/
theorem wordAt_get {d : DataMem} {a : BitVec 64} {x : UInt8} (h : d.get? a = some x) : WordAt d a 1 x.toNat := by
  have h1 := wordAt_byte (d := d) (a := a) (by rw [h]; rfl)
  unfold bt at h1
  rw [h] at h1
  exact h1

/-- The first byte of a word. -/
theorem word_head {d : DataMem} {a : BitVec 64} {v t : Nat} (h : WordAt d a 8 v)
    (h1 : WordAt d a 1 t) : v % 256 = t := by
  have h2 := h.byte (i := 0) (by decide)
  have h3 := h1.byte (i := 0) (by decide)
  rw [h2, Option.some.injEq] at h3
  have h4 := congrArg UInt8.toNat h3
  have h5 : t < 256 := by rw [← h1.2]; exact wordOf_lt_pow _ _ 1
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at h4
  omega

/-- A byte that a walk writes. -/
theorem byte_written [Kraken.Labels] {E : Env} {L : SState} {m1 : MachineData} (hm : Match E L m1) {r o i sz : Nat}
    {b : BitVec 64} {v : Sym} (hr : E.regions[r]? = some (b, sz)) (ho : o < sz)
    (hw : findWrite r o L.mem = some (v, i)) :
    m1.dmem.get? (b + BitVec.ofNat 64 o) = some (byteOf (v.eval E) i) := by
  rw [hm.mem r b sz hr o ho]
  unfold memByte
  rw [hw]

theorem bt_lt (d : DataMem) (a : BitVec 64) : bt d a < 256 := UInt8.toNat_lt _

/-- A loaded byte. -/
theorem EnvOf.byte [Kraken.Labels] (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz))
    (hm : (m.dmem.get? (b + BitVec.ofNat 64 o)).isSome) :
    ((Sym.load r o 1).eval E).toNat = bt m.dmem (b + BitVec.ofNat 64 o) :=
  h.loadN hr (wordAt_byte hm) (Nat.lt_trans (bt_lt _ _) (by decide))

/-- A pointer into a region. -/
theorem EnvOf.ptr [Kraken.Labels] (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz)) {z : Int} (hz : z = (o : Int)) :
    (Sym.ptr r z).eval E = b + BitVec.ofNat 64 o := by
  subst hz
  exact eval_ptr (h.at_ hr) o

/-- **A word of a region that a walk does not write.** -/
theorem EnvOf.wordKeep [Kraken.Labels] (h : EnvOf E m regs) {L : SState} {m1 : MachineData} (hm : Match E L m1)
    (hr : regs[r]? = some (b, sz)) (hle : o + n ≤ sz) (hno : ∀ i < n, findWrite r (o + i) L.mem = none)
    (hw : WordAt m.dmem (b + BitVec.ofNat 64 o) n v) : WordAt m1.dmem (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [addr_add, hm.mem r b sz (h.at_ hr) (o + i) (by omega)]
    unfold memByte
    rw [hno i hi, h.mem]

/-- The address of a region. -/
theorem EnvOf.ptr0 [Kraken.Labels] (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz)) : (Sym.ptr r 0).eval E = b :=
  (h.ptr (o := 0) hr rfl).trans (BitVec.add_zero b)

theorem EnvOf.regv [Kraken.Labels] (h : EnvOf E m regs) (q : Reg64) : (Sym.reg q).eval E = m.regs.get64 q := h.reg q

/-- Its number. -/
theorem EnvOf.regN [Kraken.Labels] (h : EnvOf E m regs) {q : Reg64} {x : Nat} (hx : (m.regs.get64 q).toNat = x) :
    ((Sym.reg q).eval E).toNat = x := by
  rw [h.regv]
  exact hx

/-- A register that a walk leaves. -/
theorem EnvOf.keepR [Kraken.Labels] (h : EnvOf E m regs) {L : SState} {m1 : MachineData} (hm : Match E L m1) {q : Reg64}
    (hq : L.reg q = some (.reg q)) :
    m1.regs.get64 q = m.regs.get64 q := (hm.regs q _ hq).trans (h.reg q)

/-- Its number. -/
theorem EnvOf.keepN [Kraken.Labels] (h : EnvOf E m regs) {L : SState} {m1 : MachineData} (hm : Match E L m1) {q : Reg64}
    (hq : L.reg q = some (.reg q)) {x : Nat} (hx : (m.regs.get64 q).toNat = x) : (m1.regs.get64 q).toNat = x := by
  rw [h.keepR hm hq]
  exact hx

/-- A register that a walk leaves at a region's start. -/
theorem EnvOf.ptrR [Kraken.Labels] (h : EnvOf E m regs) {L : SState} {m1 : MachineData} (hm : Match E L m1) {q : Reg64}
    (hr : regs[r]? = some (b, sz)) (hq : L.reg q = some (.ptr r 0)) : m1.regs.get64 q = b :=
  (hm.regs q _ hq).trans (h.ptr0 hr)

/-- One range of a walk's writes. -/
theorem EnvOf.lim (h : EnvOf E m regs) (hr : regs[r]? = some (b, sz)) {lo hi : Nat} (hp : InLim E [(r, lo, hi)] p) :
    b.toNat + lo ≤ p.toNat ∧ p.toNat < b.toNat + hi := by
  obtain ⟨q, hq, b', sz', hb, h1, h2⟩ := hp
  rw [List.mem_singleton] at hq
  subst hq
  have hb' : some (b, sz) = some (b', sz') := (h.at_ hr).symm.trans hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  exact ⟨h1, h2⟩

theorem inLim_cons {q : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} :
    InLim E (q :: l) p ↔ InLim E [q] p ∨ InLim E l p := by
  unfold InLim
  constructor
  · rintro ⟨x, hx, h⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ⟨x, List.mem_singleton_self _, h⟩
    · exact .inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · rw [List.mem_singleton] at hx
      exact ⟨x, hx ▸ List.mem_cons_self, h⟩
    · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem inLim_nil : ¬ InLim E [] p := fun ⟨_, h, _⟩ ↦ nomatch h

end

section
variable {S f lo : Nat} {G : BitVec 64 → Prop} {rs : List (Nat × Reg64)} {kp : List Reg64} {m0 m m1 : MachineData}
  {Os Rs : List (BitVec 64 × Nat)}

/-- **A walk's environment is well formed.** -/
theorem env_wf (F : Fn S f lo G rs m0) (hk : Kept m0.dmem m.dmem) (ho : ∀ r ∈ Os ++ Rs, Off S m0 r.1 r.2 ∧ 0 < r.2)
    (hp : Os.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hx : ∀ w ∈ Os, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    {ret : BitVec 64} : (envOf f m0 m ret Os Rs).WFRo := by
  have h1 := F.stk.1
  have h2 := F.stk.2.1
  have h3 := F.le
  have hin : ∀ i < f + 8, scratchRet m0 S (fr f m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, F.at_ hi]
    omega
  have hfn : NoWrap (fr f m0) (f + 8) := by
    unfold NoWrap
    rw [F.fr_toNat]
    omega
  have hfr : ∀ q ∈ Os ++ Rs, Apart (fr f m0) (f + 8) q.1 q.2 := fun q hq ↦ by
    obtain ⟨⟨-, h4, h5⟩, h6⟩ := ho q hq
    refine apart_of_off (Nat.succ_pos _) h6 hfn h4 fun i hi hq' ↦ ?_
    obtain ⟨j, hj, he⟩ := inRange_off hq'
    exact h5 j hj (he ▸ hin i hi)
  refine wfRo_split ((fr f m0, f + 8) :: Os) Rs rfl ?_ (fun r hr ↦ ?_) ?_ fun w hw r hr ↦ ?_
  · show List.range' (1 + Os.length) Rs.length = _
    rw [List.length_cons, Nat.add_comm]
  · rw [List.cons_append] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun i hi ↦ hk _ (stackOk_mapped F.stk (hin i hi)), hfn⟩
    · obtain ⟨⟨h4, h5, -⟩, -⟩ := ho r hr
      exact ⟨fun i hi ↦ hk _ (h4 i hi), h5⟩
  · exact .cons (fun q hq ↦ hfr q (List.mem_append_left _ hq)) hp
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hfr r (List.mem_append_right _ hr)
    · exact hx w hw r hr

/-- **A byte of the caller's path**, loaded in a walk from its region at the path's byte `i`. -/
theorem In.pathByte [Kraken.Labels] (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) {p : BitVec 64}
    {n r i o sz : Nat} (ho : Off S m0 p n) (hG : ∀ i < n, ¬ G (p + BitVec.ofNat 64 i)) {E : Env}
    {regs : List (BitVec 64 × Nat)} (hE : EnvOf E m regs) (hr : regs[r]? = some (p + BitVec.ofNat 64 i, sz))
    (hi : i + o < n) : ((Sym.load r o 1).eval E).toNat = bt m0.dmem (p + BitVec.ofNat 64 (i + o)) := by
  have h1 := h.get F ho hi (hG _ hi)
  rw [hE.byte hr (by rw [addr_add, h1]; exact ho.1 _ hi), addr_add]
  unfold bt
  rw [h1]

/-- The registers the entry's walk saved. -/
theorem saves_written [Kraken.Labels] {E : Env} {L : SState} (hE : EnvOf E m0 (regsOf f m0 Os Rs))
    (hm : Match E L m1) (h : savesOk L rs = true) (hoff : ∀ q ∈ rs, q.1 + 8 ≤ f) :
    ∀ q ∈ rs, WordAt m1.dmem (fr f m0 + BitVec.ofNat 64 q.1) 8 (reg m0 q.2).toNat := fun q hq ↦ by
  have h1 := List.all_eq_true.mp h q hq
  have h2 := hoff q hq
  have h3 := word_written hm (r := 0) (o := q.1) (n := 8) (b := fr f m0) (sz := f + 8) (hE.at_ rfl) (by omega)
    (v := .reg q.2) (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h1 i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show (Sym.reg q.2).eval E = reg m0 q.2 from hE.reg q.2] at h3
  exact h3

/-- **A leaf that writes only the locals**, of a walk whose other leaves write more. -/
theorem In.quiet [Kraken.Labels] (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m) {E : Env}
    (hE : EnvOf E m (regsOf f m0 Os Rs)) {L : SState} (hm : Match E L m1)
    (hw : leafOk 0 [(0, 0, lo)] kp ⟨[], L, .at 0⟩ = true) (hd : m1.df = false) : In S f G rs kp m0 m1 := by
  simp only [leafOk, Bool.and_eq_true] at hw
  have hk := hm.kept_ro hE.wf
  have hs := hm.sameOutside_within hE.wf hw.1.2
  rw [hE.mem] at hk hs
  refine h.step F hk hs (fun p hp ↦ .inl ?_)
    (fun r hr ↦ hE.keepR hm (beq_iff_eq.mp (List.all_eq_true.mp hw.2 r hr))) hd
  have h2 := hE.lim (r := 0) rfl (show InLim E [(0, 0, lo)] p from hp)
  rw [F.fr_toNat] at h2
  have h3 := F.le
  have h4 := F.stk.1
  unfold Low
  omega

section
variable [Host] {code : List Directive} {k i : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A walk from a state of the body.** Its regions besides the frame are `Os` (written) and `Rs` (read); it writes
the locals and the ranges `lim`, which are the caller's `G`. -/
theorem In.walk (hp : NativeRustcX64.Placed code k) (F : Fn S f lo G rs m0) {st : MachineState} (h : In S f G rs kp m0 st.data)
    (Os Rs : List (BitVec 64 × Nat)) (ho : ∀ r ∈ Os ++ Rs, Off S m0 r.1 r.2 ∧ 0 < r.2)
    (hap : Os.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hx : ∀ w ∈ Os, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    {sizes ro : List Nat} {regs : List (Reg64 × Sym)} {als : List (Sym × Nat × Int)} {kn : List Write}
    {lv : List Leaf} (hw : run code jt cuts i (cutS sizes ro regs als kn) = some lv) (j : Nat)
    (lim : List (Nat × Nat × Nat)) (hchk : lv.all (leafOk j ((0, 0, lo) :: lim) kp) = true)
    (hsz : RegionsOk sizes (regsOf f m0 Os Rs)) (hro : ro = List.range' (1 + Os.length) Rs.length)
    (hpc : st.pc = Host.addrOf (k + i))
    (hr : ∀ E, EnvOf E st.data (regsOf f m0 Os Rs) → AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval E) regs)
    (hal : ∀ E, EnvOf E st.data (regsOf f m0 Os Rs) →
      AllOf (fun p ↦ p.1.eval E = E.base p.2.1 + BitVec.ofInt 64 p.2.2) als)
    (hkn : ∀ E, EnvOf E st.data (regsOf f m0 Os Rs) → ∀ w ∈ kn, ∀ i < w.n,
      E.mem0.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval E) i))
    (hlim : ∀ E, EnvOf E st.data (regsOf f m0 Os Rs) → ∀ p, InLim E lim p → G p) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ E st', EnvOf E st.data (regsOf f m0 Os Rs) → lf.Holds E k st' → In S f G rs kp m0 st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim E ((0, 0, lo) :: lim)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  subst hro
  have hE : EnvOf (envOf f m0 st.data (Host.addrOf (k + j)).toBitVec Os Rs) st.data (regsOf f m0 Os Rs) :=
    ⟨rfl, rfl, fun _ ↦ rfl, env_wf F h.kept ho hap hx⟩
  have hl : ∀ lf ∈ lv, leafOk j ((0, 0, lo) :: lim) kp lf = true := List.all_eq_true.mp hchk
  have hm : Match (envOf f m0 st.data (Host.addrOf (k + j)).toBitVec Os Rs)
      (cutS sizes (List.range' (1 + Os.length) Rs.length) regs als kn) st.data :=
    { match_ofMachine_ro (m := st.data) (ro := List.range' (1 + Os.length) Rs.length) (sregions := sizes)
        (regions := regsOf f m0 Os Rs) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + j)).toBitVec) (labels := [])
        (bounds := []) hsz (hr _ hE) trivial trivial (hal _ hE) with
      known := hkn _ hE }
  refine walk_run hp hw hE.wf (fun lf hlf ↦ ?_) hpc hm ((0, 0, lo) :: lim) (fun lf hlf ↦ ?_)
    fun lf hlf st' hh hk hs ↦ cont lf hlf _ st' hE hh ?_ hs
  · have h1 := hl lf hlf
    simp only [leafOk, Bool.and_eq_true] at h1
    have h2 := h1.1.1
    obtain ⟨c, L, stop⟩ := lf
    cases stop <;> first
      | exact trivial
      | exact congrArg (fun i ↦ (Host.addrOf (k + i)).toBitVec) (beq_iff_eq.mp h2).symm
  · have h1 := hl lf hlf
    simp only [leafOk, Bool.and_eq_true] at h1
    exact h1.1.2
  · have h1 := hl lf hlf
    simp only [leafOk, Bool.and_eq_true] at h1
    refine h.step F hk hs (fun p hp ↦ ?_) (fun r hm ↦ ?_) (hh.1.df.trans h.df)
    · rcases inLim_cons.mp hp with hp | hp
      · have h2 := hE.lim (r := 0) rfl hp
        rw [F.fr_toNat] at h2
        refine .inl ?_
        have h3 := F.le
        have h4 := F.stk.1
        unfold Low
        omega
      · exact .inr (hlim _ hE p hp)
    · exact hh.1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp h1.2 r hm))

end

/-- **The function's return**, from a leaf that popped the caller's registers. -/
theorem In.done [Kraken.Labels] (h : In S f G rs kp m0 m) {E : Env} {L : SState} {st : MachineState}
    (hE : EnvOf E m (regsOf f m0 Os Rs)) (hm : Match E L st.data) (h1 : In S f G rs kp m0 st.data)
    (hx : exitChk L f rs kp = true) (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 f 8).eval E)) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S G m0 st.data := by
  simp only [exitChk, Bool.and_eq_true] at hx
  obtain ⟨⟨⟨hsp, hrs⟩, hkp⟩, hall⟩ := hx
  have word : ∀ v : BitVec 64, BitVec.ofNat 64 v.toNat = v := fun v ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have cs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data r = reg m0 r := fun r hr ↦ by
    have h2 := List.all_eq_true.mp hall r hr
    simp only [Bool.or_eq_true] at h2
    rcases h2 with h3 | h3
    · obtain ⟨q, hq, h4⟩ := List.any_eq_true.mp h3
      obtain rfl := Sym.Reg64.eq_of_beq h4
      refine (hm.regs q.2 _ (beq_iff_eq.mp (List.all_eq_true.mp hrs q hq))).trans ?_
      rw [hE.load (r := 0) rfl (h.saved q hq), word]
    · obtain ⟨q, hq, h4⟩ := List.any_eq_true.mp h3
      obtain rfl := Sym.Reg64.eq_of_beq h4
      exact h1.keep q hq
  refine ⟨?_, ?_, ⟨fun r hr ↦ cs r (calleeSaved_mem hr), h1.kept⟩, h1.df, h1.same⟩
  · have h2 : WordAt m.dmem (fr f m0 + BitVec.ofNat 64 f) 8 (retOf m0).toBitVec.toNat := by
      rw [fr_top]
      exact h.ret
    rw [hpc, hE.load (r := 0) rfl h2, word]
    exact Int64.ofBitVec_toBitVec _
  · refine (hm.regs .rsp _ (beq_iff_eq.mp hsp)).trans ?_
    rw [hE.ptr (r := 0) rfl rfl, BitVec.ofNat_add, ← BitVec.add_assoc, fr_top]

end

end

end ProverAsm.Runtime.Topo.PathBack
