module

public import ProverX64V3Clmul.Ntt.Deep.DeferGrow
public import ProverX64V3Clmul.Ntt.Deep.DeferLen

/-!
# The scratch's paths of a deferred task, with the bytes they access (`ntt.rs`, `SCRATCH`)

From the task's view (`c69`) to the deferred `run_layers`' call (`c157`), under a step relation `C.tr` whose accesses
are within `C`'s bytes (`AccIn`). A segment of a claim (`CodeSteps`) can end at a call, so each path between two calls
that may end one is its own lemma.

- `c69_c99_warm`: the cell in use (state byte `0`), no call.
- `c69_c99_cold`: the scratch's first use (state byte `1`), through `register`.
- `c99_c157_warm`: the capacity holds the lines needed, `memset` the only call.
- `c99_call`: any capacity, to `c157` or to the entry of `do_reserve_and_handle` (`CallAt`).
- `c240_c157R`: from that call's return, `memset` the only call. The line is a new one: its bytes are a premise there.
- `warm`: the first path and the third.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverAsm.Statement.RawVec (ReservePreFor ReservePostFor)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverAsm.Runtime.X64 (Conf CallIn CallAt MemsetR)
open ProverAsm.Runtime.X64.Reserve (resBlocks)
open ProverX64V3Clmul.Runtime.Register (RegisterR)

public section

namespace DCtx

variable {x : DCtx} [Host] {k : Nat} {C : Conf} {t : Nat} {R : BitVec 64 × Nat → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The new lines zeroed and the length set** (`c122` to `c157`), the line within `C`'s bytes. -/
theorem c122_c157R (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hset : MemsetR C x.Sc)
    (hLn : ∀ l, R l → LineIn C l) (hA : At2 k x.m0 208 x.Out NoH c122 (x.P122 t) g st) (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∧ x.LineP R st'.data) st := by
  refine (c122_nextR hp hx hin hset hLn hA hR).bindR fun st1 ⟨h1, hR1⟩ ↦ ?_
  have h146 : Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c146 (x.P146 t) g' st') ∧
      x.LineP R st'.data) st1 := by
    rcases h1 with h1 | ⟨_, h1⟩
    · exact .done _ ⟨h1, hR1⟩
    · exact c139_c146R hp hx hin h1 hR1
  exact h146.bindR fun st2 ⟨⟨_, h2⟩, hR2⟩ ↦ (c146_c152R hp hx hin hLn h2 hR2).bindR fun st3 ⟨⟨_, h3⟩, hR3⟩ ↦
    c152_c157R hp hx hin h3 hR3

/-- **The borrow of a cell in use** (state byte `0`): no call. -/
theorem c69_c99_warm (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hdef : x.defer = true)
    (hs : WordAt st.data.dmem (x.cell0 + 32#64) 1 0) (hA : At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g st)
    (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g' st') ∧ x.LineP R st'.data) st :=
  (c69_defR hp hx hin hdef hA hR).monoR fun _ ⟨h, hR'⟩ ↦
    ⟨h.elim (fun h ↦ absurd (h.1.2.symm.trans hs.2) (by decide)) And.right, hR'⟩

/-- **The scratch's first use** (state byte `1`): `register`, then the borrow. -/
theorem c69_c99_cold (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hdef : x.defer = true) {Srg : Nat}
    (hreg : RegisterR C x.rt Srg) (hrg : Srg + 56 ≤ x.Sc)
    (hgot : ∀ i < 8, C.Rd (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i))
    (hs : WordAt st.data.dmem (x.cell0 + 32#64) 1 1) (hA : At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g st)
    (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g' st') ∧ x.LineP R st'.data) st := by
  refine (c69_defR hp hx hin hdef hA hR).bindR fun st1 ⟨h, hR1⟩ ↦ ?_
  rcases h with ⟨-, _, h⟩ | ⟨h0, -⟩
  · exact (c223_c229R hp hx hin hreg hrg hgot h hR1).bindR fun _ ⟨⟨_, h2⟩, hR2⟩ ↦ c229_c99R hp hx hin h2 hR2
  · exact absurd (h0.2.symm.trans hs.2) (by decide)

/-- **The borrow, the capacity holding the lines needed**: to the deferred `run_layers`' call, `memset` the only
call. -/
theorem c99_c157_warm (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hset : MemsetR C x.Sc)
    (hLn : ∀ l, R l → LineIn C l ∧ x.need ≤ l.2) (hA : At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g st)
    (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∧ x.LineP R st'.data) st := by
  refine (c99_nextR hp hx hin hA hR).bindR fun st1 ⟨h, hR1⟩ ↦ ?_
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact .done _ ⟨h, hR1⟩
  · obtain ⟨-, _, _, l, _, hF, -, hcl, -⟩ := h.p
    exact absurd (hLn l (hF.line hR1)).2 (by omega)
  · exact c122_c157R hp hx hin hset (fun l hl ↦ (hLn l hl).1) h hR1

/-- **The borrow, at any capacity**: to the deferred `run_layers`' call, or to the entry of `do_reserve_and_handle`
with the lines too few, whose return is `c240`. -/
theorem c99_call (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hset : MemsetR C x.Sc) {gs : List Label}
    (hgs : ∀ l ∈ gs, ∀ i < 8, C.Rd (gotAddr l + BitVec.ofNat 64 i)) (hLn : ∀ l, R l → LineIn C l)
    (hA : At2 k x.m0 208 x.Out NoH c99 (x.P99 t) g st) (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦
      ((∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∧ x.LineP R st'.data) ∨
      ∃ σ h, CallAt pcsReserveSym
        (fun m ↦ ReservePreFor lineBytes lineBytes true x.rt x.Sc σ h m ∧
          CallIn C gs σ x.Sc (resBlocks lineBytes h m) m)
        (ReservePostFor lineBytes lineBytes x.rt x.Sc σ h)
        (fun st2 ↦ ∃ g', At2 k x.m0 208 x.Out NoH c240 (x.P240 t) g' st2) st') st := by
  refine (c99_nextR hp hx hin hA hR).bindR fun st1 ⟨h, hR1⟩ ↦ ?_
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact .done _ (.inl ⟨h, hR1⟩)
  · exact (c233_callR hp hx hin hgs hLn h hR1).monoR fun _ h ↦ .inr h
  · exact (c122_c157R hp hx hin hset hLn h hR1).monoR fun _ h ↦ .inl h

/-- **After the lines' growth** (`c240`): to the deferred `run_layers`' call, `memset` the only call. -/
theorem c240_c157R (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hset : MemsetR C x.Sc)
    (hLn : ∀ l, R l → LineIn C l) (hA : At2 k x.m0 208 x.Out NoH c240 (x.P240 t) g st) (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∧ x.LineP R st'.data) st :=
  (c240_c122R hp hx hin hA hR).bindR fun _ ⟨⟨_, h⟩, hR'⟩ ↦ c122_c157R hp hx hin hset hLn h hR'

/-- **A deferred task with the cell in use and the capacity large enough**: from the task's view to the deferred
`run_layers`' call. -/
theorem warm (hp : Placed code k) (hx : x.Ok) (hin : x.AccIn C) (hdef : x.defer = true) (hset : MemsetR C x.Sc)
    (hLn : ∀ l, R l → LineIn C l ∧ x.need ≤ l.2) (hs : WordAt st.data.dmem (x.cell0 + 32#64) 1 0)
    (hA : At2 k x.m0 208 x.Out NoH c69 (x.P69 t) g st) (hR : x.LineP R st.data) :
    Eventually C.tr (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c157 (x.P157 t) g' st') ∧ x.LineP R st'.data) st :=
  (c69_c99_warm hp hx hin hdef hs hA hR).bindR fun _ ⟨⟨_, h⟩, hR'⟩ ↦ c99_c157_warm hp hx hin hset hLn h hR'

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
