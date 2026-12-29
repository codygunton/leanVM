import ProverAsm.Wave0.Cert.ScanCmd

/-! Timing of the scan -/
namespace Wave0.Cert
#kernel_true scanT0 : scanOk 256 0 [] [unwStub]
#kernel_true scanT1 : scanOk 2048 65536 [unwStub] [unwStub]
end Wave0.Cert
