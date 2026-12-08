(ns writ.spec-demo.vend
  "A checkout as values: start asks for the first effect, and step reads
  each reply and asks for the next, until it is done.  Neither does the
  effects; a runner performs each request and feeds back the reply.")

(defn start [sku qty card amount]
  [:Do [:Reserve sku qty] [:Reserving card amount]])

(defn step [st reply]
  (case (first st)
    :Reserving (if (= :ok reply)
                 [:Do [:Charge (second st) (nth st 2)] [:Charging (nth st 2)]]
                 [:Done [:OutOfStock]])
    :Charging (if (= :ok reply)
                [:Done [:Paid (second st)]]
                [:Done [:PaymentDown]])))
