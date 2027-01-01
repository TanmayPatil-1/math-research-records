-- Independent enumeration of the candidate pairs and both earliest departures.
-- Decode GTFS clocks as service-day seconds so that 24:xx stays after 23:xx.
WITH
settings(window, last_second, extra) AS (
  VALUES ('through-bulletin',86371,0), ('through-bulletin',86371,90),
         ('service-day',172799,0), ('service-day',172799,90)
),
incoming AS (
  SELECT record, trip_id, stop_id,
         3600 * substr(arrival_time,1,2) + 60 * substr(arrival_time,4,2) +
         substr(arrival_time,7,2) AS sec
  FROM calls
  WHERE route_id IN ('Green-D','Green-E') AND stop_id IN ('70203','70204')
    AND drop_off_type IN ('','0')
),
outgoing AS (
  SELECT record, trip_id,
         3600 * substr(departure_time,1,2) + 60 * substr(departure_time,4,2) +
         substr(departure_time,7,2) AS sec
  FROM calls
  WHERE route_id = 'Orange' AND stop_id = '70024'
    AND pickup_type IN ('','0')
)
SELECT s.window, s.extra, i.record,
       MIN(CASE WHEN o.sec >= i.sec + t.min_wheelchair_time + s.extra THEN o.sec END),
       MIN(CASE WHEN o.sec >= i.sec + e.elevator_seconds + s.extra THEN o.sec END)
FROM settings s CROSS JOIN incoming i
JOIN transfers t ON t.from_stop_id = i.stop_id AND t.to_stop_id = '70024'
JOIN lifts e ON e.from_stop_id = t.from_stop_id AND e.to_stop_id = t.to_stop_id
            AND e.closed_elevators = '905'
LEFT JOIN outgoing o ON i.trip_id <> o.trip_id
                    AND o.sec BETWEEN i.sec + t.min_transfer_time AND i.sec + 1800
                    AND o.sec <= s.last_second
WHERE i.sec <= s.last_second
GROUP BY s.window, s.extra, i.record
ORDER BY s.window, s.extra, i.record;
