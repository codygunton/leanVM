module

public import ProverX64V3Clmul.Ntt.Transpose.Job
public import ProverAsm.Runtime.X64.LoneRoom
import ProverAsm.Heavy

/-!
# A claim of the transpose's job alone, with room in the heap

`tlm_local` runs a claim to its return or to a stop, as the worker's scratch may fail to grow. Here the heap has room,
so no allocation fails, and the claim returns with every tile of the output.

- `BdOk`: the claim's boundaries without the failed allocation.
- `tlm_room_walk`: from each of them to the next. A tile asks for at most `scratchMost t` bytes.
- `tlm_lone`: the claim's run. Its premise on the scratch's size, `t.need < 2 ^ 55`, excludes the only other stop, the
  capacity's overflow.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- **The boundary `i` of a claim where no allocation failed.** -/
def BdOk [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Bd k ka kf D t c m0 i tk st ∧ ∀ j, i = 4 * j + 3 → Bd2Ok k ka kf D t c m0 (c.start + j) tk st

/-- The most bytes that a tile asks of the allocator, for its scratch. -/
def scratchMost (t : TCapture) : Nat := 64 * (2 * t.need + 4)

end

public section

variable [Host] {k ka kf kr : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d0 : DataMem} {st : MachineState} {tk : List (BitVec 64 × Nat)}

/-- **The segments with room in the heap**, from each boundary of the claim. -/
theorem tlm_room_walk (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hd : t.SameMsg d0 D.mem) (hneed : t.need < 2 ^ 55) (hc : ClaimOf D.T D.job.tasks c) :
    RoomWalk D False (fun _ => Shared t D.job.data) t.ClaimW (t.ClaimQ d0) segs (BdOk k ka kf D t) (scratchMost t) c
      m0 := by
  intro i γ st hi ⟨hb, hok⟩ hg hpl hh hf
  have w : Here D c γ st.data.dmem := ⟨hc, hg, hpl, hh, hf⟩
  have h2 := segs_eq c
  have h3 := hc.1
  -- the boundaries that follow no request are `Bd`'s
  have ok : ∀ {i tk s}, (∀ j, i ≠ 4 * j + 3) → Bd k ka kf D t c m0 i tk s → BdOk k ka kf D t c m0 i tk s :=
    fun h hb => ⟨hb, fun j e => absurd e (h j)⟩
  cases hb with
  | start he b h0 =>
    exact (entry_seg hp h w b h0 not_false (by omega) fun s b1 h15 => ok (fun j => by omega)
      (.first (by omega) b1 h15)).monoR fun s hs => .inr (.inr (.inl hs))
  | first he b h15 =>
    obtain ⟨line, r⟩ := b.rest w
    have hw : NativeRustcX64.word st.data.dmem (rspOf m0) = r16 m0 := by
      obtain ⟨_, ha, _⟩ := id h15
      exact ha.word movable_c15
    exact (pro_head hp h b r h15 rfl).bindR fun s1 ⟨⟨_, hA⟩, hk, hs⟩ =>
      (head_seg hkr h hp w b r h3 hw not_false (by omega) (fun s b1 hc => ok (fun j => by omega)
        (.tile 0 (by omega) b1 h3 hc)) rfl hA hk hs).monoR
        fun s hs => hs.elim .inl fun hs => .inr (.inr (.inl hs))
  | next j he hb =>
    obtain ⟨b, ⟨hu, g, ha, hHG⟩ | ⟨hu, -⟩⟩ := hb
    · obtain ⟨line, r⟩ := b.rest w
      exact (head_seg hkr h hp w b r hu (ha.word movable_head) not_false (by omega) (fun s b1 hc => ok
        (fun j => by omega) (.tile j (by omega) b1 hu hc)) rfl
        (head_at2 b h r hu ha hHG rfl) (fun _ h => h) (fun _ _ => rfl)).monoR
          fun s hs => hs.elim .inl fun hs => .inr (.inr (.inl hs))
    · omega
  | tile j he b hu hc' =>
    have hn : i + 1 ≠ segs c := by omega
    refine (start_seg (Q := t.ClaimQ d0) (n := segs) (B := BdOk k ka kf D t)
      (B' := fun c m0 i tk s => (reg s.data .rax).setWidth 32 = 0 → BdOk k ka kf D t c m0 i tk s)
      hp hka hkf h w b hu hc' not_false hn
      (fun tk s hx => ⟨.asked j (by omega) (.inl hx), fun j' e => ?_⟩)
      fun tk s hx h0 => ⟨.asked j (by omega) hx, fun j' e => ?_⟩).monoR fun s hs => ?_
    · obtain rfl : j' = j := by omega
      exact .inl hx
    · obtain rfl : j' = j := by omega
      exact hx.ok h0
    rcases hs with ⟨-, hs⟩ | hs | ⟨nc, hn, hs⟩
    · exact absurd hs (Nat.not_le_of_lt hneed)
    · exact .inl hs
    · exact .inr (.inr (.inr ⟨6, _, by decide, Nat.mul_le_mul_left _ hn,
        hs.mono fun s hs e => segPost_imp (B := fun c m0 i tk s => (reg s.data .rax).setWidth 32 = 0 →
          BdOk k ka kf D t c m0 i tk s) (fun tk h => h e) hs⟩))
  | asked j he hb =>
    exact (grow_ok hkf h w (hok j he) not_false (by omega) fun tk s hx => ok (fun j => by omega)
      (.grown j (by omega) hx)).monoR fun s hs => hs.imp_right .inl
  | grown j he hb =>
    refine (end_seg hp hka hkf h w hb not_false (fun tk s hx => ok (fun j => by omega)
      (.next (j + 1) (by omega) hx)) fun s hx he => ⟨rfl, fun a h1 h4 b hb => ?_⟩).monoR fun s hs => .inl hs
    rw [hd a (Nat.lt_of_lt_of_le h4 (Nat.le_trans hc.2.1 h.tasks)) b hb]
    exact hx.1.done a h1 (by omega) b hb

/-- **A claim of the transpose's job alone, with room in the heap**: it returns, every tile of its output is made, and
room for `a` bytes is left. -/
theorem tlm_lone (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st)
    (hd : t.SameMsg d0 D.mem) (hneed : t.need < 2 ^ 55) (hc : ClaimOf D.T D.job.tasks c) (hT : D.T = 1)
    {Rm : Nat → Runtime} (L : RoomLib D.rt Rm (D.tbs c.worker)) (E : LocalJob.EntryOk D)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hsp : rspOf m0 = D.stk c.worker) (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker)
    (hm : m0.dmem = D.mem) {T : Nat} (h0 : 0 < T) (ht : TlsScratch D.σ T D.tbs D.off D.lines D.mem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
      ¬ t.ClaimW c q ∧ ¬ scratchRet m0 D.S q) {a : Nat}
    (hroom : (Rm (segs c * alignedRoom (scratchMost t) + a)).Inv D.σ D.mem) :
    Eventually (step1 Host.exe) (fun st => LoneEnd D T t.ClaimW (t.ClaimQ d0) c m0 st ∧
      ∃ σ', (Rm a).Inv σ' st.data.dmem) ⟨m0, D.job.entry⟩ :=
  (tlm_local hp hkr hka hkf h hnull hd).lone_room hT L E (tlm_room_walk hp hkr hka hkf h hd hneed hc)
    (fun _ _ _ h => h.1) (fun _ _ h => ⟨h, fun j e => by omega⟩) hc hpre hsp hid hm h0 ht hoff hroom

end

#guard_axioms tlm_lone

end ProverX64V3Clmul.Ntt.Transpose
