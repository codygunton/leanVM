module

public import ProverAsm.Runtime.X64.PoolInit.TurnNew
public import ProverAsm.Runtime.X64.PoolInit.TurnBlocks

/-!
# The first half of a turn (x86-64)

`turn_first`: from the loop's head (directive `126`) to `pthread_attr_init`'s call (`Prepared`): the new thread's `Thread`
with its name, the packet, the closure and the start block; or the machine stopped.

It joins the turn's stretches. What it takes besides the invariant is `FirstHalf`: the contracts of the functions the turn
calls, the places of the ingested code, facts of the loaded image, and two calls still open:

- `NameCall`: `format_inner` at this call; to follow from `NameFormatSpec`, which waits for `format_inner`'s proof;
- `ValueParsed`: the code that parses a value of `RUST_MIN_STACK` (directives `189` to `226`, `518` to `594`); not needed if the
  setup's premise is that the variable is not set.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

section Defs

variable [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (off T : Nat) (m : MachineData)
  (p wp : BitVec 64)

/-- **`format_inner`'s call** (OPEN: from its contract): it returns to `138` with the name, `n` bytes at `q`, a `String` at `224`
of the frame whose block the turn holds, and leaves the frame's number, the callee-saved registers and the kept statics. -/
def NameCall : Prop :=
  ∀ i σ1 tbs R st, AtFormat k rt Sc σ c P tb off T m p wp i σ1 tbs R st → Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
    (st'.pc = Host.addrOf (k + 138) ∧ rspOf st'.data = fb m + 8#64 ∧ reg st'.data .r13 = BitVec.ofNat 64 i ∧
      reg st'.data .r14 = fb m + BitVec.ofNat 64 248 ∧ WordAt st'.data.dmem (fb m + BitVec.ofNat 64 48) 8 i ∧
      StdVals tb st'.data.dmem ∧ ∃ σ2 R' q cap n, VecAt st'.data.dmem (fb m + BitVec.ofNat 64 224) q cap n ∧
        TurnAt rt Sc σ c P tb off T m p wp i σ2 tbs [(q, cap)] R' st'.data)) st

/-- **A value of `RUST_MIN_STACK` parsed** (OPEN): from `189` with the variable's bytes to `227` with some stack size, the
variable's block given back. -/
def ValueParsed : Prop :=
  ∀ i σ1 tbs Bs R L q n st, (∀ x ∈ L, x.1 ∈ nameOs) → AtValue k rt Sc σ c P tb off T m p wp i σ1 tbs Bs R L q n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 227) ∧ rspOf st'.data = fb m + 8#64 ∧
      ∃ v < 2 ^ 64, reg st'.data .r8 = BitVec.ofNat 64 v ∧
        ∃ σ2 R', NameAt rt Sc σ c P tb off T m p wp i σ2 tbs Bs R' L st'.data)) st

/-- **What the first half of a turn takes.** -/
structure FirstHalf (kx : Nat) : Prop where
  placed : Placed code k
  placedX : Placed ProverX64V3Clmul.Runtime.ThreadIdExhausted.code kx
  dfk : DfKept
  stack : 16 ≤ Sc
  name : NameCall k rt Sc σ c P tb off T m p wp
  value : ValueParsed k rt Sc σ c P tb off T m p wp
  getenv : Getenv0Spec rt Sc
  new : ThreadNewSpec rt Sc
  reg : RegisterDtorSpec rt Sc
  drop : HooksDropSpec rt Sc
  malloc : MallocSpec rt Sc
  /-- A named option: the C library has `__cxa_thread_atexit_impl`. -/
  cxa : CxaThreadAtexitLinked
  mask : ReadOnly Sc σ c P tb m (addrOf nulMask, 16)
  nul : (addrOf nulErrorLabel).toNat % 4 = 0
  envSlots : ∀ l ∈ ["getenv", "strlen"], SlotRead Sc σ c P tb m l
  const : ReadOnly Sc σ c P tb m (tnConst, 16)
  constAl : tnConst.toNat % 16 = 0
  attrSlot : SlotRead Sc σ c P tb m "pthread_attr_init"

/-- **A thread prepared**: at `pthread_attr_init`'s call, the `Thread` at `t` with its name of `l` bytes at `s0`, as it was at `d0`
but for its count, now `2`; the stack size `v`. -/
def Prepared (i : Nat) (tbs : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ v < 2 ^ 64, ∃ σ2 R t s0 l e d0 s f pk, ThreadIs d0 t s0 l ∧ StdVals tb d0 ∧
    AtAttr k rt Sc σ c P tb off T m p wp i σ2 tbs t e v d0 [(s0, l)] R s f pk st

end Defs

end

public section

variable [Host] {k kx : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp q : BitVec 64} {off T i cap n v : Nat}
  {tbs : Nat → BitVec 64} {m : MachineData} {R : List Topo.Blk}

omit [Host] in
theorem ThreadIs.keep {d d' : DataMem} {t s : BitVec 64} {l : Nat} (h : ThreadIs d t s l)
    (he : ∀ q, InRange t 48 q → d'.get? q = d.get? q) : ThreadIs d' t s l :=
  ⟨h.align, word_blk0 (n := 48) (by decide) (by decide) he h.strong,
    word_blk (o := 8) (n := 48) (by decide) (by decide) he h.weak,
    word_blk (o := 24) (n := 48) (by decide) (by decide) he h.name,
    word_blk (o := 32) (n := 48) (by decide) (by decide) he h.len, h.name0, h.len1,
    word_blk (o := 40) (n := 48) (by decide) (by decide) he h.parker⟩

/-- **From the draw of the thread's id to `pthread_attr_init`'s call.** -/
theorem from_id (H : FirstHalf k rt Sc σ c P tb off T m p wp kx) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hi1 : i + 1 < 2 ^ 64) (hnc : n ≤ cap) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 231)) (hr : rspOf st.data = fb m + 8#64)
    (h14 : reg st.data .r14 = fb m + BitVec.ofNat 64 248) (hv : reg st.data .r8 = BitVec.ofNat 64 v) (hv64 : v < 2 ^ 64)
    (a : NameAt rt Sc σ c P tb off T m p wp i σ1 tbs [(q, cap)] R (nameWords i cap q n) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Prepared k rt Sc σ c P tb off T m p wp i tbs st') st := by
  refine Eventually.bind (draw_id H.placed H.placedX H.dfk H.stack h hs nameWords_os hpc hr h14 hv hv64 a) fun st1 h1 ↦ ?_
  rcases h1 with h1 | a1
  · exact .done _ (.inl h1)
  refine Eventually.bind (turn_new H.new h hs H.const H.constAl hnc a1) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hr2, h132, h142, hw2, hv2, σ2, R2, s, hth, hi2⟩
  · exact .done _ (.inl h2)
  refine Eventually.bind (to_packet_at H.placed H.dfk H.reg H.drop H.cxa h hs hi1 hpc2 hr2 rfl h132 h142 hw2 hv2 hi2)
    fun st3 ⟨⟨σ3, R3, a3⟩, hv3, hk3⟩ ↦ ?_
  have hth3 := hth.keep fun q hq ↦ hk3 q ⟨_, List.mem_cons_self, hq⟩
  exact (turn_blocks H.placed H.dfk H.malloc h hs H.attrSlot.1 H.attrSlot.2 a3 hth3.strong).mono fun st4 h4 ↦
    h4.imp_right fun ⟨σ4, R4, s', f, pk, a4⟩ ↦ ⟨v, hv64, σ4, R4, _, s, n + 1, _, st3.data.dmem, s', f, pk, hth3, hv3, a4⟩

/-- **The first half of a turn.** -/
theorem turn_first (H : FirstHalf k rt Sc σ c P tb off T m p wp kx) (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) (hi1 : i + 1 < 2 ^ 64) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 126))
    (hi : SpawnInv rt Sc σ c P tb off T m p wp i σ1 tbs st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Prepared k rt Sc σ c P tb off T m p wp i tbs st') st := by
  refine Eventually.bind (to_format H.placed H.dfk h hs (by omega) hpc hi) fun st1 a1 ↦ ?_
  refine Eventually.bind (H.name i σ1 tbs _ st1 a1) fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hr2, h132, h142, h48, hv2, σ2, R2, q, cap, n, hvec, hi2⟩
  · exact .done _ (.inl h2)
  refine Eventually.bind (from_format H.placed H.dfk h hs hpc2 hr2 h132 h142 h48 hvec hi2 hv2)
    fun st3 ⟨hr3, h143, a3, hpc3⟩ ↦ ?_
  -- from `227` with a stack size
  have from227 : ∀ {st4 : MachineState} {v : Nat} {σ4 : RtState} {R4 : List Topo.Blk}, st4.pc = Host.addrOf (k + 227) →
      rspOf st4.data = fb m + 8#64 → reg st4.data .r8 = BitVec.ofNat 64 v → v < 2 ^ 64 →
      NameAt rt Sc σ c P tb off T m p wp i σ4 tbs [(q, cap)] R4 (nameWords i cap q n) st4.data →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Prepared k rt Sc σ c P tb off T m p wp i tbs st') st4 :=
    fun hpc4 hr4 hv hv64 a4 ↦ Eventually.bind (keep_min H.placed H.dfk h hs nameWords_os hpc4 hr4 a4)
      fun _ ⟨hpc5, hr5, h145, h85, a5⟩ ↦ from_id H h hs hi1 hvec.2.2.2 hpc5 hr5 h145 (h85.trans hv) hv64 a5
  rcases hpc3 with hpc3 | ⟨hpc3, v, hv64, hv⟩
  · refine Eventually.bind (read_min H.placed H.dfk H.getenv h hs H.mask H.nul H.envSlots nameWords_os hpc3 hr3 h143 a3)
      fun st4 h4 ↦ ?_
    rcases h4 with h4 | ⟨hpc4, hr4, h84, σ4, R4, a4⟩ | ⟨σ4, R4, q', n', a4⟩
    · exact .done _ (.inl h4)
    · exact from227 hpc4 hr4 h84 (by decide) a4
    · refine Eventually.bind (H.value i σ4 tbs _ R4 _ q' n' st4 nameWords_os a4) fun st5 h5 ↦ ?_
      rcases h5 with h5 | ⟨hpc5, hr5, v, hv64, hv, σ5, R5, a5⟩
      · exact .done _ (.inl h5)
      · exact from227 hpc5 hr5 hv hv64 a5
  · exact from_id H h hs hi1 hvec.2.2.2 hpc3 hr3 h143 hv hv64 a3

end

#guard_axioms turn_first

end ProverAsm.Runtime.X64.PoolInit
