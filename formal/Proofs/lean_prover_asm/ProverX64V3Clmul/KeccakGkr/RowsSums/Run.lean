module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Acc
public import ProverAsm.Runtime.ClaimTls
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `rows_and_sums`' claim closures: from their two walks to their contract

A claim closure calls `__tls_get_addr` once, after its prologue. The call may change every byte that is not the claim's own, so the walk after it starts
again from the memory that the call leaves:
- `Prol`: what the prologue leaves to the rest: callee-saved registers and the frame's words;
- `CallAt`, `BackAt`: the machine at the call, and at its return, over the memory from which the claim goes on; `Done`: at the claim's return;
- `rows_run_of`: `RowsRun` from the walk to the call and the walk from its return.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

/-- What a prologue leaves: the frame's size, registers and words of the frame, their values from the claim's entry. -/
structure Prol where
  fsz : Nat
  rg : List (Reg64 × (Cx → BitVec 64))
  fw : List (Nat × (Cx → BitVec 64))

/-- The frame's base. -/
def Prol.fb (D : Prol) (x : Cx) : BitVec 64 := rspOf x.m0 - BitVec.ofNat 64 D.fsz

/-- Another data memory at the entry. -/
def Cx.withMem (x : Cx) (d : DataMem) : Cx := { x with m0 := { x.m0 with dmem := d } }

/-- The registers and the words are apart from the return address, and do not depend on the entry's memory. -/
structure Prol.Ok (D : Prol) : Prop where
  room : ∀ w ∈ D.fw, w.1 + 8 ≤ D.fsz
  low : ∀ w ∈ D.fw, 8 ≤ w.1
  saved : ∀ p ∈ D.rg, calleeSaved p.1 = true
  regV : ∀ p ∈ D.rg, ∀ x d, p.2 (Cx.withMem x d) = p.2 x
  wordV : ∀ w ∈ D.fw, ∀ x d, w.2 (Cx.withMem x d) = w.2 x
  pos : 16 ≤ D.fsz
  al : D.fsz % 16 = 0

/-- A claim on the row closure `src`, `n` rows, the constant at `lc`. -/
structure Fits [Host] (D : Prol) (src : RowSrc) (lc : Label) (n : Nat) (x : Cx) : Prop extends Good x where
  hsrc : x.src = src
  hlc : x.lc = lc
  hn : x.n = n
  hfsz : x.fsz = D.fsz

/-- Words of the frame that hold registers of the entry, by offset and ghost. -/
def fwOf (l : List (Nat × Nat)) : List (Nat × (Cx → BitVec 64)) := l.map fun p ↦ (p.1, fun x ↦ fixedG x.m0 x.fsz p.2)

/-- At the call of `__tls_get_addr`. -/
structure CallAt [Host] (D : Prol) (k : Nat) (x : Cx) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 14)
  rsp : rspOf st.data = D.fb x
  rdi : st.data.regs.get64 .rdi = addrOf (workerId ++ "@TLSLD")
  regs : ∀ p ∈ D.rg, st.data.regs.get64 p.1 = p.2 x
  words : ∀ w ∈ D.fw, ∀ i < 8, st.data.dmem.get? (D.fb x + BitVec.ofNat 64 (w.1 + i)) = some (Sym.byteOf (w.2 x) i)
  same : SameOutside x.m0.dmem st.data.dmem (scratch x.m0 x.S)
  kept : Kept x.m0.dmem st.data.dmem
  df : st.data.df = false

/-- Back from the call, `x`'s memory the one from which the claim goes on. -/
structure BackAt [Host] (D : Prol) (k : Nat) (x : Cx) (st : MachineState) : Prop where
  mem : st.data.dmem = x.m0.dmem
  df : st.data.df = false
  pc : st.pc = Host.addrOf (k + 14)
  rsp : rspOf st.data = D.fb x + 8#64
  rax : reg st.data .rax = x.tb
  regs : ∀ p ∈ D.rg, st.data.regs.get64 p.1 = p.2 x
  words : ∀ w ∈ D.fw, ∀ i < 8, x.m0.dmem.get? (D.fb x + BitVec.ofNat 64 (w.1 + i)) = some (Sym.byteOf (w.2 x) i)

/-- At the claim's return, its own bytes hold its effect on the memory of `x`. -/
def Done [Host] (x : Cx) (st : MachineState) : Prop :=
  st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ Saved x.m0 st.data ∧ Keep x st.data ∧
    ∀ q, x.Own q → st.data.dmem.get? q = (rsEff x.E x.T x.src.row x.n x.c x.m0.dmem).get? q

end

public section

/-- The fixed ghosts are. -/
theorem fixedG_ok (m0 : MachineData) (fsz : Nat) : Fixed m0 fsz (fixedG m0 fsz) :=
  ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩

variable [Host] {k : Nat} {D : Prol} {src : RowSrc} {lc : Label}

omit [Host] in
/-- The words of `fwOf` do not depend on the entry's memory. -/
theorem fwOf_ok {l : List (Nat × Nat)} (hl : ∀ p ∈ l, p.2 < 16) : ∀ w ∈ fwOf l, ∀ x d, w.2 (Cx.withMem x d) = w.2 x := by
  intro w hw x d
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
  have := hl p hp
  show fixedG (Cx.withMem x d).m0 _ p.2 = fixedG x.m0 _ p.2
  generalize p.2 = j at this
  interval_cases j <;> rfl

/-- The frame's words of a prologue that pushes registers, after the call: the return address too. -/
theorem BackAt.frame {x : Cx} {st : MachineState} (hb : BackAt D k x st) (h : Good x) {l : List (Nat × Nat)} (hl : D.fw = fwOf l)
    {W : List Write} (hW : ∀ w ∈ W, (w.off = D.fsz ∧ w.v = .var 16) ∨ ∃ p ∈ l, w.off = p.1 ∧ w.v = .var p.2) :
    ∀ w ∈ W, ∀ i < 8, ∃ j, w.v = .var j ∧ x.m0.dmem.get? (D.fb x + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (fixedG x.m0 x.fsz j) i) := by
  intro w hw i hi
  rcases hW w hw with ⟨h1, h2⟩ | ⟨p, hp, h1, h2⟩
  · refine ⟨16, h2, ?_⟩
    rw [h1, BitVec.ofNat_add, ← BitVec.add_assoc, show D.fb x + BitVec.ofNat 64 D.fsz = rspOf x.m0 from BitVec.sub_add_cancel _ _, (fixedG_ok x.m0 x.fsz).ret]
    refine get?_of_word (fun j hj ↦ ?_) hi
    have := h.stk.2.2 (x.S + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  · refine ⟨p.2, h2, ?_⟩
    rw [h1]
    exact hb.words (p.1, fun x ↦ fixedG x.m0 x.fsz p.2) (by rw [hl]; exact List.mem_map_of_mem hp) i hi

/-- **`RowsRun` from the two walks**, which do not stop (`Stp` is any set), with the runtime's budget of stack below the frame. -/
theorem rows_run_of (hD : D.Ok) {rt : Runtime} {S T n : Nat} {tbs : Nat → BitVec 64} {E : RsEnv} {vt cell : BitVec 64} {Stp : MachineState → Prop}
    (hS : rt.budget + D.fsz ≤ S)
    (hloc : src.Local) (hrow : 0 < E.rowsP.toNat)
    (hcall : ∀ {x : Cx} {tr : MachineState → (MachineState → Prop) → Prop}, Fits D src lc n x → Lift tr x.Rd x.Wr →
      Eventually tr (CallAt D k x) ⟨x.m0, Host.addrOf k⟩)
    (hrest : ∀ {x : Cx} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}, Fits D src lc n x → Lift tr x.Rd x.Wr →
      BackAt D k x st → Eventually tr (Done x) st) : RowsRun rt S T tbs (Host.addrOf k) lc E src n vt cell Stp := by
  intro c hc m hm _ hn
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, hinv, -, hdf⟩ := hm
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hpos := hD.pos
  let x : Cx := ⟨E, src, lc, T, n, c, m, S, tbs c.worker, D.fsz⟩
  have h : Fits D src lc n x :=
    { st := hc1, le := hc2, w := hc3, rdi := hrdi, rsi := hrsi, rdx := hrdx, stk := hst, al := hal, room := by show D.fsz ≤ S; omega, df := hdf
      geo := hinv.geo hrow, loc := hloc, inv := hinv, off := hJ, num := hn, hsrc := rfl, hlc := rfl, hn := rfl, hfsz := rfl }
  have hl : Lift (RunStepIn Host.exe rt.loose (Mine S (tbs c.worker) (RsRd E src lc) (ownW (slotV E T) (rowsOf E n) c) m)
      fun q ↦ ownW (slotV E T) (rowsOf E n) c q ∨ scratchRet m S q) x.Rd x.Wr := fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))
  have hf : Fixed x.m0 x.fsz (fixedG x.m0 x.fsz) := fixedG_ok _ _
  have hfb : (D.fb x).toNat + D.fsz = (rspOf m).toNat := h.toGood.fb hf
  have hfr : ∀ i < D.fsz + 8, scratchRet m S (D.fb x + BitVec.ofNat 64 i) ∧ (D.fb x + BitVec.ofNat 64 i).toNat = (D.fb x).toNat + i :=
    fun i hi ↦ h.toGood.frameB hf hi
  have hrsp : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := h.toGood.rsp
  have hbase : D.fb x + BitVec.ofNat 64 D.fsz = rspOf m := BitVec.sub_add_cancel _ _
  have hsc : ∀ q, scratch m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := fun q ↦ KeccakGkr.scratch_iff hrsp.1
  have hsr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q ↦ KeccakGkr.scratchRet_iff hrsp.1 hrsp.2
  show TlsGo _ _ _ _ _ _ _ _ _ 1 _
  rw [TlsGo]
  refine (hcall h hl).monoR fun st1 hat ↦ .inr ?_
  have hsame : SameOutside m.dmem st1.data.dmem (scratch m S) := hat.same
  have hkept : Kept m.dmem st1.data.dmem := hat.kept
  have hrs1 : (rspOf st1.data).toNat = (D.fb x).toNat := congrArg BitVec.toNat hat.rsp
  -- the callee's stack is below the frame
  have hstk1 : StackOk st1.data (S - D.fsz) := by
    refine ⟨by omega, by omega, fun i hi ↦ hkept _ ?_⟩
    have e : rspOf st1.data - BitVec.ofNat 64 (S - D.fsz) + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i := by
      rw [hat.rsp, ← hbase, show BitVec.ofNat 64 S = BitVec.ofNat 64 (S - D.fsz) + BitVec.ofNat 64 D.fsz by rw [← BitVec.ofNat_add]; congr 1; omega]
      generalize BitVec.ofNat 64 (S - D.fsz) = u
      generalize BitVec.ofNat 64 D.fsz = v
      generalize D.fb x = w
      bv_omega
    rw [e]
    exact hst.2.2 i (by omega)
  have hscr1 : ∀ q, scratchRet st1.data (S - D.fsz) q → scratchRet m S q := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff hstk1.1 hstk1.2.1] at hq
    exact (hsr q).2 (by omega)
  have hn8 := hinv.noWrap.2.2.2.2.2.2.2.1
  have hidx : ∀ q, InRange (addrOf (workerId ++ "@TLSLD")) 16 q → RsRd E src lc q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  have hoff : ∀ q, RsJ E src lc T n q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hsame q fun hs ↦ hJ q (LibcWitness.scratch_scratchRet hs) hq
  have hrdi1 : reg st1.data .rdi = addrOf (workerId ++ "@TLSLD") := hat.rdi
  refine ⟨⟨fun q hq ↦ hsame q fun hs ↦ hq (.inr (LibcWitness.scratch_scratchRet hs)), hkept⟩, S - D.fsz,
    ⟨by omega, hat.pc, hstk1, hscr1, fun q hq ↦ hidx q (by rw [hrdi1] at hq; exact hq), by rw [hrdi1]; exact fun i hi ↦ hkept _ (hinv.tls.1 i hi),
      by rw [hrdi1]; exact hn8, (by call_rule hat.df)⟩, fun st' d' hback hag hJd ↦ ?_⟩
  -- the claim's bytes after the call
  have hmine : ∀ q, Mine S (tbs c.worker) (RsRd E src lc) (ownW (slotV E T) (rowsOf E n) c) m q → ¬ scratch st1.data (S - D.fsz) q →
      d'.get? q = st1.data.dmem.get? q := fun q hq hns ↦ (hag q hq).trans (hback.mem q hq hns)
  have hown : ∀ q, ownW (slotV E T) (rowsOf E n) c q → RsJ E src lc T n q := fun q hq ↦ .inr (Cx.Own.job (x := x) h.toGood hq)
  have hnJ : ∀ q, RsJ E src lc T n q → ¬ scratch st1.data (S - D.fsz) q := fun q hq hs ↦
    hJ q (hscr1 q (LibcWitness.scratch_scratchRet hs)) hq
  have hR : ∀ q, RsRd E src lc q → d'.get? q = m.dmem.get? q := fun q hq ↦
    (hmine q (.inl hq) (hnJ q (.inl hq))).trans (hoff q (.inl hq))
  have hW : ∀ q, ownW (slotV E T) (rowsOf E n) c q → d'.get? q = m.dmem.get? q := fun q hq ↦
    (hmine q (.inr (.inl hq)) (hnJ q (hown q hq))).trans (hoff q (hown q hq))
  have hN : ∀ q, Num (tbs c.worker) q → d'.get? q = m.dmem.get? q := fun q hq ↦
    (hmine q (.inr (.inr (.inr hq))) fun hs ↦ hn.stack q hq (hscr1 q (LibcWitness.scratch_scratchRet hs))).trans
      (hsame q fun hs ↦ hn.stack q hq (LibcWitness.scratch_scratchRet hs))
  have hF : ∀ o < D.fsz + 8, d'.get? (D.fb x + BitVec.ofNat 64 o) = st1.data.dmem.get? (D.fb x + BitVec.ofNat 64 o) := fun o ho ↦ by
    have h1 := hfr o ho
    refine hmine _ (.inr (.inr (.inl h1.1))) fun hs ↦ ?_
    rw [KeccakGkr.scratch_iff hstk1.1, h1.2] at hs
    omega
  have hSk : ∀ q, scratchRet m S q → (d'.get? q).isSome := fun q hq ↦ by
    rw [hag q (.inr (.inr (.inl hq)))]
    exact hback.mapped q (.inr (.inr (.inl hq))) (hkept q (LocalJob.mapped_at hst.2.2 hq))
  -- the machine from which the claim goes on
  let x2 : Cx := x.withMem d'
  have h2 : Fits D src lc n x2 :=
    { st := hc1, le := hc2, w := hc3, rdi := hrdi, rsi := hrsi, rdx := hrdx, al := hal, room := h.room, df := hdf, geo := h.geo, loc := hloc, off := hJ
      hsrc := rfl, hlc := rfl, hn := rfl, hfsz := rfl
      stk := ⟨hst.1, hst.2.1, fun i hi ↦ hSk _ (inRange_ofNat hi (by have := hst.2.1; omega))⟩
      inv := hinv.frame hloc hR hJd
      num := ⟨hn.word.of_agree fun i hi ↦ hN _ (in_of hn.noWrap hi), hn.noWrap, hn.stack, hn.job⟩ }
  have hret : ∀ i < 8, d'.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    have h1 := hfr (D.fsz + i) (by omega)
    rw [← hbase, BitVec.add_assoc, ← BitVec.ofNat_add, hF _ (by omega)]
    refine hsame _ fun hs ↦ ?_
    rw [hsc, h1.2] at hs
    omega
  have hword : word d' (rspOf m) = word m.dmem (rspOf m) := by
    have hmr : ∀ i < 8, (m.dmem.get? (rspOf m + BitVec.ofNat 64 i)).isSome := fun i hi ↦ by
      have := hst.2.2 (S + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    exact byteOf_inj fun i hi ↦ Option.some.inj ((get?_of_word (fun j hj ↦ by rw [hret j hj]; exact hmr j hj) hi).symm.trans
      ((hret i hi).trans (get?_of_word hmr hi)))
  have hrax : reg st'.data .rax = tbs c.worker := by
    have hw : wordOf st1.data.dmem (addrOf (workerId ++ "@TLSLD") + 8#64) 8 = 0 := by
      rw [← hinv.tls.2.2]
      refine wordOf_congr fun i hi ↦ hoff _ (.inl (hidx _ ?_))
      rw [show addrOf (workerId ++ "@TLSLD") + 8#64 = addrOf (workerId ++ "@TLSLD") + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact in_of hn8 (by omega)
    rw [hback.rax, hrdi1, hw]
    exact BitVec.add_zero _
  have hB : BackAt D k x2 ⟨{ st'.data with dmem := d' }, st'.pc⟩ :=
    ⟨rfl, hback.df, hback.pc.trans hat.ret, hback.rsp.trans (congrArg (· + 8#64) hat.rsp), hrax,
      fun p hp ↦ (hback.regs p.1 (hD.saved p hp)).trans ((hat.regs p hp).trans (hD.regV p hp x d').symm), fun w hw i hi ↦ by
        have hr := hD.room w hw
        have hv := hD.wordV w hw x d'
        show d'.get? (D.fb x + _) = some (Sym.byteOf (w.2 (x.withMem d')) i)
        rw [hv]
        exact (hF _ (by omega)).trans (hat.words w hw i hi)⟩
  rw [TlsGo]
  have hl2 : Lift (RunStepIn Host.exe rt.loose (Mine S (tbs c.worker) (RsRd E src lc) (ownW (slotV E T) (rowsOf E n) c) m)
      fun q ↦ ownW (slotV E T) (rowsOf E n) c q ∨ scratchRet m S q) x2.Rd x2.Wr := fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))
  refine (hrest h2 hl2 hB).monoR fun st3 ⟨e1, e2, e3, e4, e5⟩ ↦ .inr ⟨⟨fun q hq ↦ ?_, e3.2⟩, e1.trans ?_, e2, e3.1, e4.1, fun q hq ↦ ?_⟩
  · exact e4.2 q fun hs ↦ hs.elim (fun hs ↦ hq (.inr (LibcWitness.scratch_scratchRet hs))) fun hs ↦ hq (.inl hs)
  · show Int64.ofBitVec (word d' (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hword]
  · refine (e5 q hq).trans ?_
    have F := rs_folds hloc (hinv.geo hrow)
    rcases hq with hq | hq
    · exact F.slotEff c d' m.dmem (fun p hp ↦ hp.elim (hR p) fun hp ↦ hW p (.inl hp)) q hq
    · exact F.ownEff c d' m.dmem (fun p hp ↦ hR p hp) q hq

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
