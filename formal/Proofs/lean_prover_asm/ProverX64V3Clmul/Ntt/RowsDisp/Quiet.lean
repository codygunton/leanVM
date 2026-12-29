module

public import ProverX64V3Clmul.Ntt.RowsDisp.Open
public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# A dispatch of `rows`: the wait after `drain`, and what the site shows of its call

The wait: `drain`'s return, the loop that closes `Pool::entry` (`lock cmpxchgq`), the spin on `Pool::exited`, and the
label after it, its `out`. The other workers may still run claims. The site holds the pool in a callee-saved register
and may load words of its frame (`PubSite.slots`), which nobody writes. `PubSite.Ok.quiet` is the contract's
`QuietWait`, from the check of the code (`PubSite.Ok.wait`); `PubSite.Ok.at_out` the registers at `out`.

`DrainEntry.dispatchAt`: with the wait and the claims' stops, the site meets `DispatchAt`: all that the pool's contract
asks beside the job's own code. The claims may reach any stop entry (`stopsOk_atStop`): the scratch's allocation can
fail, and the site raises a claim's panic again.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (stopsOk_atStop po_add po_in po_off)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {X : PubSite} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in its register; `J` its states before the
call. -/
theorem PubSite.Ok.quiet (hX : X.Ok) (hk : NativeRustcX64.Placed code k)
    {J : MachineState → Prop}
    (hJ : ∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m → reg st.data .rdi = p →
      ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) (hK : (X.waitCtx p m).Ok)
    (hret : retOf m = Host.addrOf (k + X.ret)) :
    QuietWait Host.exe p (X.waitCtx p m).Slot m J (Host.addrOf (k + X.ret + X.out))
      (Quiet.Inv (X.waitCtx p m) (k + X.ret) X.waitTable) :=
  Quiet.quietWait_of (K := X.waitCtx p m) (o := X.out) (kn := []) (Quiet.Frag.of_placed hk X.ret (X.out + 1)) hK
    hJ (fun _ _ h => by cases h) hret hX.wait

/-- **At `out`** the wait is over, RSP and the pool's register and the kept ones are as the call left them, and the
slots' registers hold the slots' words. -/
theorem PubSite.Ok.at_out (hX : X.Ok) (hk : NativeRustcX64.Placed code k) {st : MachineState}
    (h : Quiet.Inv (X.waitCtx p m) (k + X.ret) X.waitTable st) (hpc : st.pc = Host.addrOf (k + X.ret + X.out)) :
    rspOf st.data = rspOf m + 8#64 ∧ (∀ r ∈ X.pR :: X.saved, st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.df = false ∧ ∀ y ∈ X.slots, st.data.regs.get64 y.2 =
        BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 y.1) 8) := by
  have hok := hX.after
  unfold PubSite.afterOk at hok
  have hall := List.all_eq_true.mp hok
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := X.out) (Quiet.Frag.of_placed hk X.ret (X.out + 1)) h hpc
    (fun x hx => of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hX.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  obtain ⟨h, ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha, hy⟩ := Bool.and_eq_true_iff.mp ha
  have hsp := hs.regs _ (Quiet.getR_mem (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2))
  refine ⟨?_, fun r hr => ?_, hs.df, fun y hm => ?_⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (X.waitCtx p m) .rsp + BitVec.ofNat 64 0 := hsp
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · obtain ⟨hne, hg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ha r hr)
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (X.waitCtx p m) r + BitVec.ofNat 64 0 :=
      hs.regs _ (Quiet.getR_mem (of_decide_eq_true hg))
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right (of_decide_eq_true hne)] at h
    exact h
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
    have hz : (y, j) ∈ X.slots.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by
      rw [List.getElem?_eq_getElem hj, e])
    obtain ⟨o, ho, h⟩ := hs.regs _ (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp hy _ hz)))
    have ho : (X.slots.map (·.1))[j]? = some o := ho
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, e] at ho
    obtain rfl := Option.some.inj ho
    exact h

end

/-! ## The site's part of the dispatch -/

section
variable [Host] {k : Nat} {X : PubSite} {c : Call} {ls : Nat → BitVec 64 × Nat} {σ : RtState}

/-- **The words of the frame that the wait loads stay as they are during the dispatch** (`Disp.SlotsOk`). -/
theorem slots_since {m md : MachineData} {S S' : Nat} {job : Job} {stk : Nat → BitVec 64} {mem : DataMem}
    {slot : BitVec 64 → Prop} {stop : MachineState → Prop} (hT2 : 2 ≤ c.T)
    (E : EntryOk c.rt S c.σ c.T c.pool c.wp c.cell c.sc [] job.vtable m)
    (L : CallSince c.T c.pool c.wp [] c.σ c.sc.lines m.dmem σ ls md.dmem)
    (A : SiteOn m md S S' c.pool slot fun _ => False) (hk : ∀ q, slot q → (md.dmem.get? q).isSome) :
    (dispOf c.rt S' c.T c.sc.tbs c.sc.off job c.cell σ ls 0 md slot (fun _ => False) stop stk mem).SlotsOk := by
  obtain ⟨hsS, -, -, hso, -, hgo⟩ := E.rt
  have hsh := E.shared.2.2.2.1
  have hcell : ∀ w < c.T, ∀ q, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q →
      InRegions (c.sc.regions c.T) q := fun w hw q hq =>
    ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩, hq⟩
  have hline : ∀ w < c.T, ∀ q, InRange (lineBlock (c.sc.lines w)).1 (lineBlock (c.sc.lines w)).2 q →
      InRegions (c.sc.regions c.T) q := fun w hw q hq =>
    ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  intro q hq
  obtain ⟨hr, hn⟩ := A.slot q hq
  have hm := BarFix.mapped hsS.2.2 hr
  have hl : ¬ Loose c.σ c.T c.sc.lines [] m.dmem q := by
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact hso q hr h
    · rw [← Option.not_isSome, hm] at h
      cases h
    · exact E.scr q (hline w hw q h) hr
    · exact (E.given q h).1 hr
  have hg : GotApart q 1 := fun l hsym i hi h => by
    obtain rfl := BarFix.one h
    exact hgo l hsym i hi hr
  have hpb : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs m.dmem q := fun h => (hsh q h).1 hr
  obtain ⟨h1, h2⟩ := free_byte (S' := S') (c0 := 0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ => False)
    (stop := stop) hT2 E L A.rdi hpb hg not_false
  refine ⟨hk q (hq.elim id False.elim), hn, h2, fun h => h1 (.inl h),
    ⟨fun h => hl (L.own q h), hg, fun w hw h => ?_⟩, ?_, fun h => (E.vt q h).2.2.1 hr,
    fun h => hpb (.inl (.inr (.inr (.inr (.inr h))))), fun h => (E.shared.2.2.2.2.1 hT2 q h).1 hr⟩
  · exact h.elim (fun h => E.scr q (hcell w hw q h) hr) fun h => hl (L.lines w hw q h)
  · rintro (h | h | h)
    · exact hpb (.inl (.inr (.inl h)))
    · exact hpb (.inl (.inr (.inr (.inl h))))
    · exact hpb (.inl (.inr (.inr (.inr (.inl h)))))

/-- **What the site shows of its call of `drain`**: every premise of the pool's contract but the job's `Safe`, for
claims of `S` bytes of stack that may reach any stop entry. -/
theorem DrainEntry.dispatchAt {m0 m : MachineData} {o : MachineState} {S : Nat}
    (E : DrainEntry X c k S ls σ m0 o m) (hk : NativeRustcX64.Placed code k) (hX : X.Ok)
    (hp : Pre X c) (hS : S + drainFrame + 608 ≤ c.S)
    (h : PoolSite X c ls σ m0) :
    DispatchAt c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls c.wp o m (X.waitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + X.ret + X.out)) (c.poJ X k S σ.thr o.data)
      (Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable) AtStop := by
  have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  have hsp : (X.waitCtx c.pool m).sp = c.fbase + 8#64 := by
    show rspOf m + 8#64 = _
    rw [E.rsp]
  have hoff : ∀ o ∈ (X.waitCtx c.pool m).offs, o + 16 ≤ 616 := fun o ho => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
    exact (hX.slots y hy).1
  have hat : ∀ o, (X.waitCtx c.pool m).sp + BitVec.ofNat 64 o = c.fbase + BitVec.ofNat 64 (8 + o) := fun o => by
    rw [hsp]
    exact po_off _ 8 o
  -- a byte of a slot is one of the frame's, above the return slot
  have hKS : ∀ q, (X.waitCtx c.pool m).Slot q → InRange c.fbase 616 q ∧ c.fbase.toNat + 8 ≤ q.toNat :=
    fun q ⟨o, ho, hq⟩ => by
      have h := hoff o ho
      rw [hat, po_in (by decide) (by omega)] at hq
      exact ⟨by rw [NativeRustcX64.Sym.inRange_iff hB]; omega, by omega⟩
  have hKm : ∀ q, InRange c.fbase 616 q → (m.dmem.get? q).isSome := fun q hq => E.mem.kept q (h.stk q (hp.fr_stk hq))
  have hnw : c.pool.toNat + 640 ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  have hne : X.pR ≠ .rsp := fun e => by
    have hc := hX.pool.1
    rw [e] at hc
    exact absurd hc (by unfold Open.callee; simp)
  have hK : (X.waitCtx c.pool m).Ok := ⟨E.pool, hne, by
      show c.pool.toNat + (poolExited + 8) ≤ 2 ^ 64
      unfold poolExited
      omega,
    fun o ho => by
      have h := hoff o ho
      rw [hat, po_add (by omega)]
      omega,
    fun o ho i hi => by
      have h := hoff o ho
      rw [hat, po_off]
      exact hKm _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)),
    fun o ho => ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx => by
      have ho := hoff o ho
      rw [hat, po_off] at hx
      exact (h.stack_off hp (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))).1
        ⟨h.two, .inl (BarFix.sub hx (by decide) (by decide))⟩⟩
  have hSO : SiteOn c.m0 m c.S S c.pool (X.waitCtx c.pool m).Slot fun _ => False :=
    ⟨E.rdi, E.pre.1, fun q hq => (hp.callee_stk hS E.rsp hq).1,
      fun q hq => hq.elim (fun hq => ⟨hp.fr_stk (hKS q hq).1, fun hx =>
        Nat.not_lt.mpr (hKS q hq).2 (hp.callee_stk hS E.rsp hx).2⟩) False.elim⟩
  have hq : QuietWait Host.exe c.pool (X.waitCtx c.pool m).Slot m (c.poJ X k S σ.thr o.data)
      (Host.addrOf (k + X.ret + X.out)) (Quiet.Inv (X.waitCtx c.pool m) (k + X.ret) X.waitTable) :=
    hX.quiet hk E.saved hK E.ret
  exact {
    pre := E.pre
    cellEq := E.cellEq
    rtAt := E.rtAt
    tls := E.tls
    cells := E.cells
    loc := E.stk
    there := E.there
    room := E.room
    entry0 := E.entry0
    exited0 := E.exited0
    opened := ⟨_, E.opened _⟩
    quiet := by
      rw [E.rdi]
      exact hq
    stops := stopsOk_atStop
    slots := fun _ _ => slots_since h.two hp.entry (E.mem.since h hX hp) hSO fun q hq => hKm q (hKS q hq).1
    pool := fun _ _ => barFix_of_since (sc := c.sc) h.two hp.entry (E.mem.since h hX hp) hSO }

end

end

#guard_axioms PubSite.Ok.quiet
#guard_axioms PubSite.Ok.at_out
#guard_axioms DrainEntry.dispatchAt

end ProverX64V3Clmul.Ntt.RowsDisp
