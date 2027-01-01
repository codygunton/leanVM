module

public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.LibcWitness.Common
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Model.Whir.Recursive.Fold
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirGlueClosure0
import ProverAsm.Heavy

/-!
# WHIR's jobs that fill a buffer chunk by chunk: their contract (x86-64)

`parallel::chunks_mut(out, w, f)` runs `f` on the chunks of `w` elements of `out`. Seven jobs of the opening are such dispatches: `fold_lsb`, `glue`,
`fold_lanes`, the two of `induce_basis` and the two of `Terms::lift`. Their trampolines read the same chain of pointers and compute a chunk's
bounds with the same code, and differ in what they compute for an element.

- `ChunkEnv`: the chain. `data` points to `e`; `e` holds the closure `cl` and the view `v`; the view holds the buffer, the width and the length.
- `ChunkJob`: what one job adds: the element's size, what its closure reads (`Rd`), what memory holds there (`Src`), and the bytes of each new
  element (`new`), which may hang on the element's old bytes (`glue` adds to them).
- `ChunkInv`: the job's invariant. `ChunksRun`: the contract, the confined walk of each claim (`ClaimRunIn`).
- `ChunkJob.Ok`: what a job shows of its own data, once. With it a claim is confined to its chunks (`ChunkJob.confined`), and concurrent claims
  do not meet (`ChunkJob.apart`): these are the premises of `ClaimRunIn.dispatch`.

No claim allocates and none stops: a bounds check that fails is ruled out by `ChunkInv`, a zero width by `width`. So the set of stops is free.

The first two jobs are `fold_lsb`'s (`foldLsbJob`) and `glue`'s (`glueJob`).
-/

namespace ProverX64V3Clmul.Whir.Chunks

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Whir (EsAt)

@[expose] public section

/-! ## The family -/

/-- **The chain of pointers of `chunks_mut`'s job**: the environment `data` holds `e`; `e` holds the address of the closure `cl` and that of the
view `v`; the view holds the buffer `base`, the width and the length. -/
structure ChunkEnv where
  data : BitVec 64
  e : BitVec 64
  cl : BitVec 64
  v : BitVec 64
  base : BitVec 64

/-- **A job that fills `n` elements of `sz` bytes, `w` in a chunk.** -/
structure ChunkJob extends ChunkEnv where
  sz : Nat
  w : Nat
  n : Nat
  /-- The bytes that the closure reads besides the chain and its own chunk. -/
  Rd : BitVec 64 → Prop
  /-- What memory holds there. -/
  Src : DataMem → Prop
  /-- Byte `i < sz` of the new element `j < n`, from the memory at the claim's entry. -/
  new : DataMem → Nat → Nat → UInt8

namespace ChunkJob

variable (J : ChunkJob)

/-- The chain's bytes. -/
def Chain (p : BitVec 64) : Prop := InRange J.data 8 p ∨ InRange J.e 16 p ∨ InRange J.v 24 p

/-- All that a claim reads besides its chunks. -/
def Reads (p : BitVec 64) : Prop := J.Chain p ∨ J.Rd p

/-- The buffer's bytes. -/
def Out (p : BitVec 64) : Prop := InRange J.base (J.sz * J.n) p

/-- The first element of chunk `t`; the end of the buffer for a later one. -/
def lo (t : Nat) : Nat := min J.n (J.w * t)

/-- The bytes of claim `c`'s chunks. -/
def W (c : Claim) (p : BitVec 64) : Prop :=
  J.sz * J.lo c.start ≤ (p - J.base).toNat ∧ (p - J.base).toNat < J.sz * J.lo c.stop

/-- **A claim's effect**: each element of its chunks is the new one, computed from the memory at the claim's entry. -/
def eff (c : Claim) (d : DataMem) : DataMem :=
  writeBytes d (J.base + BitVec.ofNat 64 (J.sz * J.lo c.start))
    (fun i ↦ J.new d ((J.sz * J.lo c.start + i) / J.sz) ((J.sz * J.lo c.start + i) % J.sz)) (J.sz * (J.lo c.stop - J.lo c.start))

/-- **The job's invariant**: the chain, with a positive width; what the closure reads; the buffer mapped, and apart from all that a claim reads. -/
structure ChunkInv (d : DataMem) : Prop where
  data : WordAt d J.data 8 J.e.toNat
  cl : WordAt d J.e 8 J.cl.toNat
  view : WordAt d (J.e + 8#64) 8 J.v.toNat
  base : WordAt d J.v 8 J.base.toNat
  widthAt : WordAt d (J.v + 8#64) 8 J.w
  len : WordAt d (J.v + 16#64) 8 J.n
  width : 0 < J.w
  noWrap : NoWrap J.data 8 ∧ NoWrap J.e 16 ∧ NoWrap J.v 24
  mapped : Mapped d J.base (J.sz * J.n)
  fits : J.base.toNat + J.sz * J.n < 2 ^ 64
  apart : ∀ p, J.Out p → ¬ J.Reads p
  src : J.Src d

/-- The job's bytes. -/
def Bytes (p : BitVec 64) : Prop := J.Reads p ∨ J.Out p

/-- The job as the dispatch publishes it: `⌈n / w⌉` chunks. -/
def job (vt : BitVec 64) (entry : Int64) : Job := ⟨J.data, vt, (J.n + J.w - 1) / J.w, entry⟩

/-- **The contract of a trampoline of the family**, with `S` bytes of stack: each claim is a confined walk from `ChunkInv` to the claim's effect. -/
def ChunksRun [Host] (rt : Runtime) (S T : Nat) (vt cell : BitVec 64) (entry : Int64) (Stp : MachineState → Prop) : Prop :=
  ClaimRunIn rt S T (J.job vt entry) cell J.ChunkInv J.Bytes J.eff J.W (fun _ ↦ J.Reads) Stp

/-- **What a job shows of its own data**: a new element hangs on what the closure reads and on its old bytes; the data stays what it is while its
bytes do. -/
structure Ok : Prop where
  size : 0 < J.sz
  new : ∀ d d' j, j < J.n → (∀ p, J.Rd p → d.get? p = d'.get? p) →
    (∀ i < J.sz, d.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = d'.get? (J.base + BitVec.ofNat 64 (J.sz * j + i))) →
    ∀ i < J.sz, J.new d j i = J.new d' j i
  src : ∀ d d', J.Src d → (∀ p, J.Rd p → d'.get? p = d.get? p) → J.Src d'

end ChunkJob

/-! ## `fold_lsb`: `out[j] = interp(x[2j], x[2j + 1], r)` -/

/-- Where `fold_lsb`'s closure finds its data: `cl` holds `u`; at `u` the address `xp` and the length of `x`, and the address `rp` of `r`. -/
structure FoldLsbAt extends ChunkEnv where
  u : BitVec 64
  xp : BitVec 64
  rp : BitVec 64

/-- The bytes of `F192`s' product tables: `shuffle` for a 128-bit register, twice that for a 256-bit one. -/
def shuffle : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

/-- A table at its label, aligned as its aligned load asks. -/
def TabAt [Kraken.Labels] (d : DataMem) (l : Label) (bs : List UInt8) : Prop :=
  BytesAt d (addrOf l) bs ∧ (addrOf l).toNat % bs.length = 0

/-- **`fold_lsb`'s job**: `n` outputs in chunks of `ROUND_CHUNK = 2048`, each pair of `xs` folded at `r`. -/
def foldLsbJob [Kraken.Labels] (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := 2048
  n := n
  Rd p := InRange A.cl 8 p ∨ InRange A.u 24 p ∨ InRange A.rp 24 p ∨ InRange A.xp (24 * xs.length) p ∨
    InRange (addrOf ".LCPI723_0") 32 p ∨ InRange (addrOf ".LCPI723_1") 16 p
  Src d := WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.xp.toNat ∧ WordAt d (A.u + 8#64) 8 xs.length ∧ WordAt d (A.u + 16#64) 8 A.rp.toNat ∧
    BytesAt d A.rp r.toBytes ∧ EsAt d A.xp xs ∧ 2 * n ≤ xs.length ∧
    NoWrap A.cl 8 ∧ NoWrap A.u 24 ∧ NoWrap A.rp 24 ∧
    TabAt d ".LCPI723_0" (shuffle ++ shuffle) ∧ TabAt d ".LCPI723_1" shuffle
  new _ j i := (ProverAsm.Model.Whir.Recursive.interp (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) r).toBytes.getD i 0

/-- The trampoline of `fold_lsb`'s job. -/
def foldLsbLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir8fold_lsb00E0E0E0B3A_"

/-- **To prove: `fold_lsb`'s trampoline meets the contract** on `760` bytes of stack (six pushes and `712`), and no claim stops. -/
def FoldLsbRun [Host] : Prop :=
  ∀ k, Placed Closure0Closure0Closure0.code k → ∀ rt S T vt cell A xs r n Stp, 760 ≤ S →
    (foldLsbJob A xs r n).ChunksRun rt S T vt cell (Kraken.label! foldLsbLabel) Stp

/-! ## `glue`: `w[j] += s₀·b₀[j] + s₁·b₁[j]` -/

/-- Where `glue`'s closure finds its data: `cl` holds `u`; at `u` the addresses `cp` of the chunk's width, `pend` of the pending claims and `sl` of
the scalars' slice, whose two scalars are at `sp`. A pending claim is 48 bytes: the `Vec` of its weight, then its value. -/
structure GlueAt extends ChunkEnv where
  u : BitVec 64
  cp : BitVec 64
  pend : BitVec 64
  sl : BitVec 64
  sp : BitVec 64
  bp : Fin 2 → BitVec 64

/-- The `F192` at `a`. -/
def eAt (d : DataMem) (a : BitVec 64) : E :=
  E.ofLimbs (K.ofLane (wordOf d a 8).toUInt64) (K.ofLane (wordOf d (a + 8#64) 8).toUInt64) (K.ofLane (wordOf d (a + 16#64) 8).toUInt64)

/-- **`glue`'s job**: `n` entries of the weight in chunks of `w`, each with the two pending weights `b` added, scaled by `s`. -/
def glueJob [Kraken.Labels] (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) : ChunkJob where
  toChunkEnv := A.toChunkEnv
  sz := 24
  w := w
  n := n
  Rd p := InRange A.cl 8 p ∨ InRange A.u 24 p ∨ InRange A.cp 8 p ∨ InRange A.pend 96 p ∨ InRange A.sl 16 p ∨ InRange A.sp 48 p ∨
    (∃ i, InRange (A.bp i) (24 * (b i).length) p) ∨ InRange (addrOf ".LCPI690_0") 32 p ∨ InRange (addrOf ".LCPI690_1") 16 p
  Src d := WordAt d A.cl 8 A.u.toNat ∧ WordAt d A.u 8 A.cp.toNat ∧ WordAt d (A.u + 8#64) 8 A.pend.toNat ∧ WordAt d (A.u + 16#64) 8 A.sl.toNat ∧
    WordAt d A.cp 8 w ∧ WordAt d A.sl 8 A.sp.toNat ∧ WordAt d (A.sl + 8#64) 8 2 ∧ EsAt d A.sp [s 0, s 1] ∧
    (∀ i : Fin 2, WordAt d (A.pend + BitVec.ofNat 64 (48 * i + 8)) 8 (A.bp i).toNat ∧
      WordAt d (A.pend + BitVec.ofNat 64 (48 * i + 16)) 8 (b i).length ∧ EsAt d (A.bp i) (b i) ∧ n ≤ (b i).length) ∧
    NoWrap A.cl 8 ∧ NoWrap A.u 24 ∧ NoWrap A.cp 8 ∧ NoWrap A.pend 96 ∧ NoWrap A.sl 16 ∧
    TabAt d ".LCPI690_0" (shuffle ++ shuffle) ∧ TabAt d ".LCPI690_1" shuffle
  new d j i := (eAt d (A.base + BitVec.ofNat 64 (24 * j)) + s 0 * (b 0).getD j 0 + s 1 * (b 1).getD j 0).toBytes.getD i 0

/-- The trampoline of `glue`'s job. -/
def glueLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192Kj1_NCINvB4_10chunks_mutB13_NCINvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir4glueKj2_E0E0E0E0B2D_"

/-- **To prove: `glue`'s trampoline meets the contract** on `904` bytes of stack (six pushes and `856`), and no claim stops. -/
def GlueRun [Host] : Prop :=
  ∀ k, Placed WhirGlueClosure0.code k → ∀ rt S T vt cell A b s w n Stp, 904 ≤ S →
    (glueJob A b s w n).ChunksRun rt S T vt cell (Kraken.label! glueLabel) Stp

end

/-! ## The dispatch's premises, once for the family -/

public section

namespace ChunkJob

variable {J : ChunkJob} {d : DataMem} {c : Claim} {p : BitVec 64}

theorem lo_le (t : Nat) : J.lo t ≤ J.n := Nat.min_le_left _ _

theorem lo_mono {s t : Nat} (h : s ≤ t) : J.lo s ≤ J.lo t := by
  have := Nat.mul_le_mul_left J.w h
  simp only [lo]; omega

/-- A claim's bytes are the buffer's. -/
theorem W.out (h : J.W c p) : J.Out p := by
  have := Nat.mul_le_mul_left J.sz (J.lo_le c.stop)
  simp only [W, Out, InRange] at h ⊢; omega

instance : Decidable (J.W c p) := inferInstanceAs (Decidable (_ ∧ _))

/-- **A read of a claim's effect.** -/
theorem get?_eff (hf : J.base.toNat + J.sz * J.n < 2 ^ 64) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (J.eff c d).get? p = if J.W c p then some (J.new d ((p - J.base).toNat / J.sz) ((p - J.base).toNat % J.sz)) else d.get? p := by
  have h1 := Nat.mul_le_mul_left J.sz (J.lo_le c.start)
  have h2 := Nat.mul_le_mul_left J.sz (J.lo_le c.stop)
  have h3 : J.sz * (J.lo c.stop - J.lo c.start) = J.sz * J.lo c.stop - J.sz * J.lo c.start := Nat.mul_sub ..
  have hx : (BitVec.ofNat 64 (J.sz * J.lo c.start)).toNat = J.sz * J.lo c.start := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [eff, get?_writeBytes _ _ _ _ _ (by omega), h3]
  by_cases h : J.W c p
  · have h' := h
    simp only [W] at h'
    have he : (p - (J.base + BitVec.ofNat 64 (J.sz * J.lo c.start))).toNat = (p - J.base).toNat - J.sz * J.lo c.start := by bv_omega
    rw [ite_eq_left (by omega), ite_eq_left h, he, Nat.add_sub_cancel' h'.1]
  · rw [ite_eq_right h, ite_eq_right]
    intro hlt
    apply h
    simp only [W]
    constructor <;> bv_omega

/-- **Concurrent claims do not meet**: their chunks are apart, and no claim writes what another reads. -/
theorem apart (hi : J.ChunkInv d) {c c' : Claim} (h : RangesApart c c') (hw : J.W c p) : ¬ J.W c' p ∧ ¬ J.Reads p := by
  refine ⟨fun hw' ↦ ?_, hi.apart p hw.out⟩
  simp only [W] at hw hw'
  rcases h with h | h
  · have := Nat.mul_le_mul_left J.sz (J.lo_mono h); omega
  · have := Nat.mul_le_mul_left J.sz (J.lo_mono h); omega

/-- **The claims are confined to their chunks**, where the dispatcher's number at `cell` is none of the job's bytes. -/
theorem confined (ok : J.Ok) (hf : J.base.toNat + J.sz * J.n < 2 ^ 64) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ J.Bytes (cell + BitVec.ofNat 64 i)) : Confined J.eff J.W (fun _ ↦ J.Reads) cell := by
  refine ⟨fun c d p hp ↦ by rw [get?_eff hf, ite_eq_right hp], fun c d d' h p hp ↦ ?_,
    fun c i hi ↦ ⟨fun hw ↦ hcell i hi (.inr hw.out), fun hr ↦ hcell i hi (.inl hr)⟩⟩
  rw [get?_eff hf, get?_eff hf, ite_eq_left hp, ite_eq_left hp]
  have hs := ok.size
  have hp' := hp
  simp only [W] at hp'
  set x := (p - J.base).toNat with hx
  have hlo : J.lo c.start ≤ x / J.sz := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hp'.1)
  have hhi : x / J.sz < J.lo c.stop := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hp'.2)
  refine congrArg some (ok.new d d' _ (Nat.lt_of_lt_of_le hhi (J.lo_le _)) (fun q hq ↦ h q (.inl (.inr hq))) (fun i hi ↦ h _ (.inr ?_)) _ (Nat.mod_lt _ hs))
  have hn := Nat.mul_le_mul_left J.sz (J.lo_le c.stop)
  have e1 : J.sz * J.lo c.start ≤ J.sz * (x / J.sz) := Nat.mul_le_mul_left _ hlo
  have e2 : J.sz * (x / J.sz) + J.sz ≤ J.sz * J.lo c.stop := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hhi
  simp only [W]
  rw [toNat_add_ofNat_sub J.base (by omega)]
  omega

/-- The invariant holds of each memory that agrees on what a claim reads, with the buffer mapped. -/
theorem ChunkInv.of_agree (ok : J.Ok) {d' : DataMem} (h : J.ChunkInv d) (hr : ∀ q, J.Reads q → d'.get? q = d.get? q)
    (hm : ∀ q, J.Out q → (d'.get? q).isSome) : J.ChunkInv d' := by
  have hn := h.noWrap
  have hw : ∀ {a : BitVec 64} {o N v : Nat}, (∀ q, InRange a N q → J.Chain q) → NoWrap a N → o + 8 ≤ N →
      WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a + BitVec.ofNat 64 o) 8 v := fun {a o N v} hc hN ho hv ↦ by
    refine hv.of_agree fun i hi ↦ hr _ (.inl (hc _ ?_))
    simp only [NoWrap] at hN
    rw [add_ofNat_add, InRange, toNat_add_ofNat_sub a (by omega)]
    omega
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 0 := fun a ↦ (BitVec.add_zero a).symm
  refine ⟨?_, ?_, hw (fun _ h ↦ .inr (.inl h)) hn.2.1 (by decide) h.view, ?_, hw (fun _ h ↦ .inr (.inr h)) hn.2.2 (by decide) h.widthAt,
    hw (fun _ h ↦ .inr (.inr h)) hn.2.2 (by decide) h.len, h.width, hn, fun i hi ↦ hm _ ?_, h.fits, h.apart,
    ok.src d d' h.src fun q hq ↦ hr q (.inr hq)⟩
  · rw [z J.data]; exact hw (fun _ h ↦ .inl h) hn.1 (by decide) (by rw [← z]; exact h.data)
  · rw [z J.e]; exact hw (fun _ h ↦ .inr (.inl h)) hn.2.1 (by decide) (by rw [← z]; exact h.cl)
  · rw [z J.v]; exact hw (fun _ h ↦ .inr (.inr h)) hn.2.2 (by decide) (by rw [← z]; exact h.base)
  · have := h.fits
    rw [Out, InRange, toNat_add_ofNat_sub J.base (by omega)]; exact hi

end ChunkJob

end

/-! ## The loop over a claim's chunks, once for the family

A job's proof is then three runs of its code: the entry, one chunk (`turn`), and the return. What memory holds after several chunks, that the
invariant still holds at the next one, and that a claim's effect is that of its chunks are here. -/

@[expose] public section

namespace ChunkJob

variable (J : ChunkJob)

/-- **From `d` to `d'` the elements `a` to `b` were made new**, by a claim entered at `m`: their bytes are those of `new d`, and nothing else
changed but the claim's stack. -/
structure Grown (m : MachineData) (S a b : Nat) (d d' : DataMem) : Prop where
  new : ∀ j, a ≤ j → j < b → ∀ i < J.sz, d'.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new d j i)
  same : ∀ p, ¬ scratch m S p → ¬ (J.sz * a ≤ (p - J.base).toNat ∧ (p - J.base).toNat < J.sz * b) → d'.get? p = d.get? p
  kept : Kept d d'

/-- **What is left to prove of one job's code**, for claim `c` entered at `m`, with `R` the confined step: states `At t` at the head of chunk `t`
(at the end of the loop for `t = c.stop`), the run from the entry to the first, the run of one chunk from a memory of the job's invariant, and the
run from the end to the return. -/
structure Turns [Host] (S : Nat) (entry : Int64) (R : MachineState → (MachineState → Prop) → Prop) (c : Claim) (m : MachineData) where
  At : Nat → MachineState → Prop
  enter : Eventually R (fun st ↦ At c.start st ∧ J.Grown m S (J.lo c.start) (J.lo c.start) m.dmem st.data.dmem) ⟨m, entry⟩
  turn : ∀ t st, c.start ≤ t → t < c.stop → At t st → J.ChunkInv st.data.dmem →
    Eventually R (fun st' ↦ At (t + 1) st' ∧ J.Grown m S (J.lo t) (J.lo (t + 1)) st.data.dmem st'.data.dmem) st
  leave : ∀ st, At c.stop st → Eventually R (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧ st'.data.dmem = st.data.dmem) st

end ChunkJob

end

public section

namespace ChunkJob

variable {J : ChunkJob} {m : MachineData} {S a b e : Nat} {d d' d'' : DataMem}

/-- No byte of the claim's stack is the job's. -/
abbrev Off (J : ChunkJob) (m : MachineData) (S : Nat) : Prop := ∀ p, scratchRet m S p → ¬ J.Bytes p

theorem Grown.refl (J : ChunkJob) (m : MachineData) (S a : Nat) (d : DataMem) : J.Grown m S a a d d :=
  ⟨fun _ h h' ↦ absurd h' (by omega), fun _ _ _ ↦ rfl, fun _ h ↦ h⟩

/-- What a claim reads is as it was. -/
theorem Grown.reads (h : J.Grown m S a b d d') (hi : J.ChunkInv d) (hoff : Off J m S) (hb : b ≤ J.n) {q : BitVec 64} (hq : J.Reads q) :
    d'.get? q = d.get? q := by
  refine h.same q (fun hs ↦ hoff q (LibcWitness.scratch_scratchRet hs) (.inl hq)) fun hw ↦ hi.apart q ?_ hq
  have := Nat.mul_le_mul_left J.sz hb
  simp only [Out, InRange]; omega

/-- **The invariant holds again after some elements.** -/
theorem Grown.inv (ok : J.Ok) (h : J.Grown m S a b d d') (hi : J.ChunkInv d) (hoff : Off J m S) (hb : b ≤ J.n) : J.ChunkInv d' :=
  hi.of_agree ok (fun _ hq ↦ h.reads hi hoff hb hq) fun q hq ↦ h.kept q (by
    have := hi.mapped (q - J.base).toNat hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this)

/-- **Elements `a` to `b`, then `b` to `e`**: the second run computes from the first's memory, which still holds what it reads. -/
theorem Grown.trans (ok : J.Ok) (hi : J.ChunkInv d) (hoff : Off J m S) (h : J.Grown m S a b d d') (h' : J.Grown m S b e d' d'')
    (hab : a ≤ b) (hbe : b ≤ e) (he : e ≤ J.n) : J.Grown m S a e d d'' := by
  have hf := hi.fits
  have hen := Nat.mul_le_mul_left J.sz he
  have e1 := Nat.mul_le_mul_left J.sz hab
  have e2 := Nat.mul_le_mul_left J.sz hbe
  have hx : ∀ j < J.n, ∀ i < J.sz, (J.base + BitVec.ofNat 64 (J.sz * j + i) - J.base).toNat = J.sz * j + i ∧
      ¬ scratch m S (J.base + BitVec.ofNat 64 (J.sz * j + i)) := fun j hj i hii ↦ by
    have h1 : J.sz * j + J.sz ≤ J.sz * J.n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    have h2 := toNat_add_ofNat_sub J.base (x := J.sz * j + i) (by omega)
    exact ⟨h2, fun hs ↦ hoff _ (LibcWitness.scratch_scratchRet hs) (.inr (by rw [Out, InRange, h2]; omega))⟩
  refine ⟨fun j hja hje i hii ↦ ?_, fun p hs hp ↦ ?_, fun p hp ↦ h'.kept p (h.kept p hp)⟩
  · obtain ⟨ho, hns⟩ := hx j (by omega) i hii
    by_cases hjb : j < b
    · have h1 : J.sz * j + J.sz ≤ J.sz * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjb
      rw [h'.same _ hns (by rw [ho]; omega), h.new j hja hjb i hii]
    · rw [h'.new j (by omega) hje i hii]
      refine congrArg some (ok.new d' d j (by omega) (fun q hq ↦ h.reads hi hoff (by omega) (.inr hq)) (fun k hk ↦ ?_) i hii)
      obtain ⟨ho', hns'⟩ := hx j (by omega) k hk
      have h1 := Nat.mul_le_mul_left J.sz (Nat.le_of_not_lt hjb)
      exact h.same _ hns' (by rw [ho']; omega)
  · rw [h'.same p hs (by omega), h.same p hs (by omega)]

/-- **A claim's effect, from its elements.** -/
theorem Grown.eff {c : Claim} (hs : 0 < J.sz) (hf : J.base.toNat + J.sz * J.n < 2 ^ 64) (h : J.Grown m S (J.lo c.start) (J.lo c.stop) d d') :
    SameOutside (J.eff c d) d' (scratch m S) := fun p hp ↦ by
  rw [get?_eff hf]
  by_cases hw : J.W c p
  · have hw' := hw
    simp only [W] at hw'
    have h1 : J.lo c.start ≤ (p - J.base).toNat / J.sz := (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; exact hw'.1)
    have h2 : (p - J.base).toNat / J.sz < J.lo c.stop := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hw'.2)
    have h3 := h.new _ h1 h2 _ (Nat.mod_lt (p - J.base).toNat hs)
    rw [Nat.div_add_mod, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h3
    rw [ite_eq_left hw, h3]
  · rw [ite_eq_right hw]; exact h.same p hp hw

/-- **The family's contract from one chunk of a job's code**: the loop over a claim's chunks, once. -/
theorem ChunksRun.of_turns [Host] {rt : Runtime} {S T : Nat} {vt cell : BitVec 64} {entry : Int64} {Stp : MachineState → Prop} (ok : J.Ok)
    (h : ∀ c m, ClaimOf T (J.job vt entry).tasks c → ClaimPre S (J.job vt entry) cell J.ChunkInv J.Bytes (fun _ _ ↦ True) c m → GotSeen m S →
      Nonempty (J.Turns S entry (RunStepIn Host.exe rt.loose (fun q ↦ J.Reads q ∨ J.W c q ∨ scratchRet m S q) (fun q ↦ J.W c q ∨ scratchRet m S q)) c m)) :
    J.ChunksRun rt S T vt cell entry Stp := by
  intro c hc m hpre hgot
  obtain ⟨L⟩ := h c m hc hpre hgot
  obtain ⟨-, -, -, -, -, hoff, -, hi, -, -⟩ := hpre
  have hoff : Off J m S := hoff
  have loop : ∀ k t st, t + k = c.stop → c.start ≤ t → L.At t st → J.Grown m S (J.lo c.start) (J.lo t) m.dmem st.data.dmem →
      Eventually (RunStepIn Host.exe rt.loose (fun q ↦ J.Reads q ∨ J.W c q ∨ scratchRet m S q) (fun q ↦ J.W c q ∨ scratchRet m S q))
        (fun st ↦ L.At c.stop st ∧ J.Grown m S (J.lo c.start) (J.lo c.stop) m.dmem st.data.dmem) st := by
    intro k
    induction k with
    | zero => intro t st ht _ hA hG; obtain rfl : t = c.stop := by omega
              exact .done _ ⟨hA, hG⟩
    | succ k ih =>
      intro t st ht hst hA hG
      refine eventually_trans _ _ _ _ (L.turn t st hst (by omega) hA (hG.inv ok hi hoff (J.lo_le t))) fun st' ⟨hA', hG'⟩ ↦
        ih (t + 1) st' (by omega) (by omega) hA' ?_
      exact hG.trans ok hi hoff hG' (J.lo_mono hst) (J.lo_mono (by omega)) (J.lo_le _)
  refine eventually_trans _ _ _ _ L.enter fun st ⟨hA, hG⟩ ↦ ?_
  have hcs := hc.1
  refine eventually_trans _ _ _ _ (loop (c.stop - c.start) c.start st (by omega) (Nat.le_refl _) hA hG) fun st ⟨hA, hG⟩ ↦ ?_
  refine eventually_weaken _ _ _ _ (fun st' ⟨h1, h2, h3, h4, h5⟩ ↦ ?_) (L.leave st hA)
  rw [← h5] at hG
  exact .inl ⟨h1, h2, hG.eff ok.size hi.fits, ⟨h3, hG.kept⟩, h4⟩

end ChunkJob

/-! ## What the two jobs show of their data -/

section data

variable {d d' : DataMem} {a : BitVec 64} {N : Nat}

/-- A word inside a range that did not change. -/
theorem word_agree (hr : ∀ p, InRange a N p → d'.get? p = d.get? p) (hN : NoWrap a N) (o : Nat) {v : Nat} (ho : o + 8 ≤ N)
    (h : WordAt d (a + BitVec.ofNat 64 o) 8 v) : WordAt d' (a + BitVec.ofNat 64 o) 8 v := by
  refine h.of_agree fun i hi ↦ hr _ ?_
  simp only [NoWrap] at hN
  rw [add_ofNat_add, InRange, toNat_add_ofNat_sub a (by omega)]; omega

/-- The first word of a range that did not change. -/
theorem word_agree0 (hr : ∀ p, InRange a N p → d'.get? p = d.get? p) (hN : NoWrap a N) {v : Nat} (ho : 8 ≤ N) (h : WordAt d a 8 v) :
    WordAt d' a 8 v := by
  rw [← BitVec.add_zero a] at h ⊢
  exact word_agree hr hN 0 (by omega) h

/-- Bytes that did not change. -/
theorem bytes_agree {bs : List UInt8} (hn : bs.length = N) (hr : ∀ p, InRange a N p → d'.get? p = d.get? p) (hN : N < 2 ^ 64) (h : BytesAt d a bs) :
    BytesAt d' a bs := fun i hi ↦ by
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h i hi

theorem es_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]; rfl

theorem es_agree {xs : List E} (hr : ∀ p, InRange a (24 * xs.length) p → d'.get? p = d.get? p) (h : EsAt d a xs) : EsAt d' a xs := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl := es_length xs
  have hN := h.1
  simp only [NoWrap] at hN
  rw [hr _ (by rw [InRange, toNat_add_ofNat_sub a (by omega)]; omega)]; exact h.2 i hi

end data

/-- **`fold_lsb`'s data is the family's.** -/
theorem foldLsb_ok [Kraken.Labels] (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) : (foldLsbJob A xs r n).Ok where
  size := show 0 < 24 by decide
  new _ _ _ _ _ _ _ _ := rfl
  src d d' h hr := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, n1, n2, n3, t1, t2⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 24 p) ↦ hr p (.inr (.inl hp))
    exact ⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
      bytes_agree (N := 24) rfl (fun p hp ↦ hr p (.inr (.inr (.inl hp)))) (by decide) h5, es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inl hp))))) h6, h7,
      n1, n2, n3, ⟨bytes_agree (N := 32) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))) (by decide) t1.1, t1.2⟩,
      ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr hp)))))) (by decide) t2.1, t2.2⟩⟩

/-- **`glue`'s data is the family's**: the new entry hangs on its own old bytes. -/
theorem glue_ok [Kraken.Labels] (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) : (glueJob A b s w n).Ok where
  size := show 0 < 24 by decide
  new d d' j _ _ ho i _ := by
    have hw : ∀ o, o + 8 ≤ 24 → wordOf d (A.base + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) 8 =
        wordOf d' (A.base + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) 8 := fun o hoo ↦ wordOf_congr fun k hk ↦ by
      rw [add_ofNat_add, add_ofNat_add]; exact ho (o + k) (by show o + k < 24; omega)
    have h0 := hw 0 (by decide)
    rw [BitVec.add_zero] at h0
    have he : eAt d (A.base + BitVec.ofNat 64 (24 * j)) = eAt d' (A.base + BitVec.ofNat 64 (24 * j)) := by
      unfold eAt
      rw [h0, show (8#64) = BitVec.ofNat 64 8 from rfl, show (16#64) = BitVec.ofNat 64 16 from rfl, hw 8 (by decide), hw 16 (by decide)]
    show (eAt d _ + _ + _).toBytes.getD i 0 = (eAt d' _ + _ + _).toBytes.getD i 0
    rw [he]
  src d d' h hr := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, n1, n2, n3, n4, n5, t1, t2⟩ := h
    have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
    have R2 := fun p (hp : InRange A.u 24 p) ↦ hr p (.inr (.inl hp))
    have R3 := fun p (hp : InRange A.cp 8 p) ↦ hr p (.inr (.inr (.inl hp)))
    have R4 := fun p (hp : InRange A.pend 96 p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
    have R5 := fun p (hp : InRange A.sl 16 p) ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))
    exact ⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
      word_agree0 R3 n3 (by decide) h5, word_agree0 R5 n5 (by decide) h6, word_agree R5 n5 8 (by decide) h7,
      es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))) h8,
      fun i ↦ ⟨word_agree R4 n4 _ (by omega) (h9 i).1, word_agree R4 n4 _ (by omega) (h9 i).2.1,
        es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hp⟩)))))))) (h9 i).2.2.1, (h9 i).2.2.2⟩,
      n1, n2, n3, n4, n5, ⟨bytes_agree (N := 32) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))) (by decide) t1.1, t1.2⟩,
      ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))) (by decide) t2.1, t2.2⟩⟩

/-- The outputs are the model's: with an even length, output `j` is entry `j` of `foldPairsA`. -/
theorem foldLsb_new [Kraken.Labels] (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) (hn : 2 * n = xs.length) (d : DataMem) {j : Nat} (hj : j < n) (i : Nat) :
    (foldLsbJob A xs r n).new d j i = ((LeanVM.Prover.foldPairsA r xs.toArray).getD j 0).toBytes.getD i 0 := by
  have h : ProverAsm.Model.Whir.Recursive.interp (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) r = (LeanVM.Prover.foldPairsA r xs.toArray).getD j 0 := by
    rw [ProverAsm.Model.Whir.Recursive.interp_eq]
    simp [LeanVM.Prover.foldPairsA, Array.getD, show j < xs.length / 2 by omega, show 2 * j < xs.length by omega, show 2 * j + 1 < xs.length by omega]
  exact congrArg (fun x : E ↦ x.toBytes.getD i 0) h

#guard_axioms ChunkJob.ChunksRun.of_turns
#guard_axioms ChunkJob.confined
#guard_axioms foldLsb_ok
#guard_axioms glue_ok

end

end ProverX64V3Clmul.Whir.Chunks
