module

public import ProverX64V3Clmul.Ntt.Transpose.JobCtx
public import ProverX64V3Clmul.Ntt.Transpose.CopyLoop
public import ProverX64V3Clmul.Ntt.Transpose.TileEnd
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: a tile without calls of the allocator

From a tile's start (`c98`) with the lines at rest, or from the return of `do_reserve_and_handle` (`c379`), a claim runs
to the tile's end without a call that ends a segment: `memset` and `memcpy` are steps of the segment (`RunStepIn`).
These theorems give that run in the claim's footprint (`jConf`), for any worker. A tile's end (`TileOut`) is the
closure's return or the head at the next tile, with lines in the worker's `SCRATCH`.

- `lane_out`: from the lane loop.
- `grown_out`: from the growth within the capacity.
- `reserved_out`: from the return of `do_reserve_and_handle`.
- `start_out`: from the tile's start, or to the call of `do_reserve_and_handle`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- **A tile's end**: the closure's return after the last tile, or the head at the next one. The worker's `SCRATCH` is
at rest and has lines. -/
def TileOut [Host] (k : Nat) (x : Ctx) (st : MachineState) : Prop :=
  ((st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
      TlmPost x.rt x.S x.σ0 x.T x.tbs x.off x.lines x.c x.m0 st.data ∧ x.t + 1 = (reg x.m0 .rdx).toNat) ∨
    ∃ g, At2 k x.m0 176 x.Out (Hh x) head (Ph { x with t := x.t + 1 }) g st (rtRel x.Rel)) ∧
    ∃ l len, 0 < l.2 ∧ RtIn x st.data l len 0

end

public section

variable [Host] {k : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {line : BitVec 64 × Nat} {d : DataMem} {u : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- `memcpy` and `memset` have the stack that a claim's calls need. -/
theorem Site.budget (h : Site D t) : D.rt.budget ≤ D.S - 232 := by
  have := h.room
  omega

/-- **From the lane loop to the tile's end.** -/
theorem lane_out (hp : NativeRustcX64.Placed code k) (h : Site D t) (r : Rest D t c m0 γ line d) (h1 : c.start ≤ u)
    (h2 : u < c.stop) (hxe : x = jctx D t c m0 γ.rt line u d)
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) :
    Eventually (jConf D t c m0 γ).tr (TileOut k x) st := by
  subst hxe
  have hx := jctx_ok h r u
  have rdi : reg m0 .rdi = D.job.data := r.pre.1
  have hb : BodyIn (jConf D t c m0 γ) (jctx D t c m0 γ.rt line u d) := body_in h rdi
  obtain ⟨l, len, hIn, hcl, h54⟩ := hA.p.buf
  obtain ⟨_, _, hF, _⟩ := id hIn
  have hpos : 0 < t.chunk := hx.chunk_pos
  have hcl : t.chunk ≤ 8 * len := hcl
  have hll : len ≤ l.2 := hF.2.2.2.1.2
  have hc : t.chunk ≤ 8 * l.2 := by omega
  have tok : γ.tok c.worker = lineTok l := line_pin r hIn (by omega)
  have run := Eventually.accMono (Rd' := (jConf D t c m0 γ).Rd) (Wr' := (jConf D t c m0 γ).Wr)
    (fun q hq => lane_rd h rdi hx tok hc (by rw [h54] at hq; exact hq))
    (fun q hq => lane_wr (d := d) (u := u) (line := line) (σ := γ.rt) tok hc (by rw [h54] at hq; exact hq))
    (lane_loopIn hp hx _ (Nat.lt_succ_self _) hA)
  refine (Eventually.of_lift (fun s P hs => (jConf D t c m0 γ).lift s P hs) run).bindR fun _ ⟨g1, h306, e1⟩ => ?_
  have hcp : CopyIn (jConf D t c m0 γ) (jctx D t c m0 γ.rt line u d) (g1 54) := by
    rw [e1, h54]
    exact copy_in h rdi r.pre.2.2.2.2.1 hx tok hc h1 h2
  exact (copy_outR hp hx (memcpyR_claim h.budget) h306 hcp).bindR fun _ ⟨_, h30, _⟩ => c30_stepL hp hx hb h30

/-- **From the growth within the capacity to the tile's end.** -/
theorem grown_out (hp : NativeRustcX64.Placed code k) (h : Site D t) (r : Rest D t c m0 γ line d) (h1 : c.start ≤ u)
    (h2 : u < c.stop) (hxe : x = jctx D t c m0 γ.rt line u d) {l : BitVec 64 × Nat}
    (hA : At2 k x.m0 176 x.Out (Hh x) c117 (P117 x l) g st (rtRel x.Rel)) :
    Eventually (jConf D t c m0 γ).tr (TileOut k x) st := by
  have hA' := hA
  subst hxe
  have hx := jctx_ok h r u
  obtain ⟨⟨-, -, -, hIn, hneed⟩, -⟩ := hA'.p
  have hpos : 0 < t.chunk := hx.chunk_pos
  have hneed : (t.chunk + 7) / 8 ≤ l.2 := hneed
  have tok : γ.tok c.worker = lineTok l := line_pin r hIn (by omega)
  exact (c117_lane hp hx (memsetR_claim h.budget) (line_in h r.pre.1 r.pre.2.2.2.2.1 tok) hA).bindR fun _ ⟨_, h192, _⟩ =>
    lane_out hp h r h1 h2 rfl h192

/-- **From the return of `do_reserve_and_handle` to the tile's end.** -/
theorem reserved_out (hp : NativeRustcX64.Placed code k) (h : Site D t) (r : Rest D t c m0 γ line d)
    (h1 : c.start ≤ u) (h2 : u < c.stop) (hxe : x = jctx D t c m0 γ.rt line u d) {l : BitVec 64 × Nat}
    (hA : At2 k x.m0 176 x.Out (Hh x) c379 (PG x 69 l) g st (rtRel x.Rel)) :
    Eventually (jConf D t c m0 γ).tr (TileOut k x) st := by
  subst hxe
  exact (c379_c117 hp (jctx_ok h r u) (body_in h r.pre.1) hA).bindR fun _ ⟨_, h117⟩ =>
    grown_out hp h r h1 h2 rfl h117

/-- **From a tile's start to its end**, or to the call of `do_reserve_and_handle` (`kRes`). -/
theorem start_out (hp : NativeRustcX64.Placed code k) (h : Site D t) (r : Rest D t c m0 γ line d) (h1 : c.start ≤ u)
    (h2 : u < c.stop) (hxe : x = jctx D t c m0 γ.rt line u d)
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) {R : MachineState → Prop}
    (kOut : ∀ st', TileOut k x st' → R st')
    (kRes : ∀ (l : BitVec 64 × Nat) (len : Nat) {st' : MachineState}, RtIn x st.data l len 0 →
      len * 8 < x.c.chunk → l.2 < (x.c.chunk + 7) / 8 → Match (c98.envAt k g st.data) w98.S8 st'.data →
      Stop.Ok (c98.envAt k g st.data) k st' (.call reserveLbl 379) → Eventually (jConf D t c m0 γ).tr R st') :
    Eventually (jConf D t c m0 γ).tr R st := by
  subst hxe
  have hx := jctx_ok h r u
  refine c98_step hp hx (body_in h r.pre.1) hA (fun _ _ _ _ _ h192 _ => ?_) kRes fun l len {_} hIn hs hr hm hpc => ?_
  · exact (lane_out hp h r h1 h2 rfl h192).monoR kOut
  · exact (grown_out hp h r h1 h2 rfl (c98_c117 hx hA hIn hs hr hm hpc).choose_spec).monoR kOut

end

#guard_axioms lane_out
#guard_axioms reserved_out
#guard_axioms start_out

end ProverX64V3Clmul.Ntt.Transpose
